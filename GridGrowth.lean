import GridMove
import Mathlib.Data.Finset.Lattice.Fold

/-! 第 (8.1) 式。显式构造可行比较点 (1, Δp)。 -/
namespace Tight.FiniteLP.Mesh
variable (g : Mesh)

lemma rat_mesh (q : ℚ) (hq : 0 < q) (h : q.den ∣ g.m) :
    ∃ n : ℕ, (n : ℝ) = g.m * (q : ℝ) := by
  obtain ⟨r,hr⟩ := h
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  have hd : (0:ℝ) < q.den := Nat.cast_pos.mpr q.den_pos
  have he : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := Rat.cast_def q
  have hn : 0 < (q.num : ℝ) := (div_pos_iff_of_pos_right hd).mp (he ▸ hq')
  refine ⟨q.num.natAbs * r, ?_⟩
  rw [Nat.cast_mul,Nat.cast_natAbs,Int.cast_abs,abs_of_pos hn,hr,Nat.cast_mul,he]
  field_simp

noncomputable def rates : g.Space
  | none => 1
  | some (j,_) => g.p j

lemma ppos (j : Fin g.d) : (0:ℝ) < g.p j := by exact_mod_cast (g.hp j).1
lemma plt (j : Fin g.d) : (g.p j : ℝ) < 1 := by exact_mod_cast (g.hp j).2

lemma long : g.m ≤ g.L * g.m := by
  have hL : 1 ≤ g.L := by have := g.hL; omega
  simpa using Nat.mul_le_mul_right g.m hL

lemma rate_node : ∃ v : g.Diag, g.candidate v ∧ loc v.val = g.rates := by
  choose n hn using fun j => g.rat_mesh _ (g.hp j).1 (g.integral j)
  have hnm (j) : n j ≤ g.m := by
    have hh := (hn j).trans_le (mul_le_of_le_one_right g.mpos.le (g.plt j).le)
    exact_mod_cast hh
  let v : g.Node := fun i => match i with
    | none => ⟨g.m,Nat.lt_succ_of_le g.long⟩
    | some (j,_) => ⟨n j,Nat.lt_succ_of_le (hnm j)⟩
  refine ⟨⟨v,fun _ => rfl⟩,⟨le_rfl,?_⟩,?_⟩
  · intro j
    change (n j : ℚ) ≤ g.m * g.p j
    exact_mod_cast (hn j).le
  funext i
  cases i with
  | none => exact div_self g.mpos.ne'
  | some p =>
    change ((n p.1 : ℝ) / g.m) = g.p p.1
    rw [hn,mul_div_cancel_left₀ _ g.mpos.ne']

def minRate : ℚ :=
  Finset.univ.inf' (show (Finset.univ : Finset (Fin g.d)).Nonempty from
    ⟨⟨0,g.hd⟩,Finset.mem_univ _⟩) (fun j => min (g.p j) (1-g.p j))

lemma minRate_pos : (0:ℝ) < g.minRate := by
  have h : 0 < g.minRate := (Finset.lt_inf'_iff _).mpr fun j _ =>
    lt_min (g.hp j).1 (sub_pos.mpr (g.hp j).2)
  exact_mod_cast h

lemma minRate_le (j : Fin g.d) :
    (g.minRate : ℝ) ≤ g.p j ∧ (g.minRate : ℝ) ≤ 1 - (g.p j : ℝ) := by
  have h : g.minRate ≤ min (g.p j) (1-g.p j) :=
    Finset.inf'_le _ (Finset.mem_univ j)
  exact_mod_cast le_min_iff.mp h

lemma minRate_lt : (g.minRate : ℝ) < 1 :=
  (g.minRate_le ⟨0,g.hd⟩).1.trans_lt (g.plt _)

lemma minRate_half : (g.minRate : ℝ) ≤ 1/2 := by
  obtain ⟨h₁,h₂⟩ := g.minRate_le ⟨0,g.hd⟩
  linarith only [h₁,h₂]

lemma rates_le (i : g.Axis) :
    g.m * g.rates i ≤ (1-(g.minRate : ℝ)) * (g.cap i : ℝ) := by
  rcases i with _ | ⟨j,b⟩
  · have hL : (2:ℝ) ≤ g.L := by exact_mod_cast g.hL
    have hh := mul_le_mul (show (1:ℝ)/2 ≤ 1 - g.minRate by linarith [g.minRate_half])
      hL (by norm_num : (0:ℝ) ≤ 2) (sub_nonneg.mpr g.minRate_lt.le)
    rw [rates,cap,Nat.cast_mul,← mul_assoc,mul_one]
    exact le_mul_of_one_le_left g.mpos.le (by linarith only [hh])
  rw [rates,cap,mul_comm (1-(g.minRate : ℝ))]
  exact mul_le_mul_of_nonneg_left (by linarith only [(g.minRate_le j).2]) g.mpos.le

variable {g} {t : g.Space} {y : g.Var → ℝ}

lemma Inside.dense (ht : Inside t) (j : Fin g.d) (b : Bool) : t (some (j,b)) ≤ 1 := by
  apply le_of_mul_le_mul_left _ g.mpos
  rw [mul_one]
  exact (ht (some (j,b))).2

lemma Feas.growth (hy : g.Feas y) (ht : Inside t) {A : ℝ} (ha : 1 ≤ A) (hb : t none ≤ A) :
    table y false t ≤ (1+A) * y g.obj / (g.minRate : ℝ)^2 := by
  obtain ⟨v,hc,he⟩ := g.rate_node
  have hs : table y false g.rates ≤ y g.obj := by
    rw [← he,table,interp_node]
    exact hy.score hc
  have hA : 0 < 1+A := by linarith only [ha]
  let μ : ℝ := g.minRate
  let w₀ := μ / (1+A)
  have hm : 0 < μ := g.minRate_pos
  have hu : μ < 1 := g.minRate_lt
  have hv : 0 < w₀ := div_pos hm hA
  have hv' : w₀ ≤ μ := div_le_self hm.le (by linarith)
  have h₁ : ∀ i, (1-(1-w₀))*t i ≤ g.rates i := by
    rintro (_ | ⟨j,b⟩)
    · rw [sub_sub_cancel,rates]
      have hh := mul_le_mul_of_nonneg_left hb hv.le
      have e : w₀ * (1+A) = μ := div_mul_cancel₀ _ hA.ne'
      linarith only [hh,e,hv,hu]
    rw [sub_sub_cancel,rates]
    exact (mul_le_of_le_one_right hv.le (ht.dense j b)).trans (hv'.trans (g.minRate_le j).1)
  have h₂ : Inside g.rates := by rw [← he]; exact loc_inside _
  have hh := (hy.move false ht h₂ (show 0 < 1-w₀ by linarith) (by linarith)
    (sub_pos.mpr hu) (by linarith) h₁ (fun i =>
      le_add_of_nonneg_of_le
        (mul_nonneg (by linarith) (mul_nonneg g.mpos.le (ht i).1)) (g.rates_le i))).trans hs
  rw [sub_sub_cancel,sub_sub_cancel] at hh
  apply (le_div_iff₀ (pow_pos hm 2)).mpr
  have e : w₀ * (1+A) = μ := div_mul_cancel₀ _ hA.ne'
  change table y false t * μ ^ 2 ≤ _
  linarith only [mul_le_mul_of_nonneg_right hh hA.le,
    congrArg (fun z => μ * z * table y false t) e]

end Tight.FiniteLP.Mesh
#print axioms Tight.FiniteLP.Mesh.rate_node
#print axioms Tight.FiniteLP.Mesh.Feas.growth
