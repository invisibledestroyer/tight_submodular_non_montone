import GridChord

/-! 用射线凹性控制任意点到可比点的变化，再经逐点最小值连接两个不可比点。 -/
noncomputable section
namespace Tight.FiniteLP.Mesh
open Set
variable {g : Mesh} {y : g.Var → ℝ} {t z : g.Space} {r s : ℝ}

def endAt (t z : g.Space) (r : ℝ) : g.Space := fun i => t i + (z i - t i) / r

lemma endAt_segment (t z : g.Space) (hr : 0 < r) :
    segment t (endAt t z r) r = z := by
  funext i
  simp only [segment,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,endAt,
    add_sub_cancel_left,mul_div_cancel₀ _ hr.ne']
  ring

lemma segment_swap (t u : g.Space) (r : ℝ) :
    segment u t (1-r) = segment t u r := by
  funext i
  simp only [segment,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
  ring

lemma Inside.lesser (ht : Inside t) (hz : Inside z) : Inside (t ⊓ z) := by
  intro i
  exact ⟨le_min (ht i).1 (hz i).1,
    (mul_le_mul_of_nonneg_left (min_le_left _ _) g.mpos.le).trans (ht i).2⟩

lemma endpoint_down (ht : Inside t) (hr : 0 < r) (h : z ≤ t)
    (hz : ∀ i, (1-r)*t i ≤ z i) : Inside (endAt t z r) ∧ endAt t z r ≤ t := by
  have e (i) : endAt t z r i ≤ t i :=
    add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (h i)) hr.le)
  refine ⟨fun i => ⟨?_, (mul_le_mul_of_nonneg_left (e i) g.mpos.le).trans (ht i).2⟩, e⟩
  apply neg_le_iff_add_nonneg'.mp
  apply (le_div_iff₀ hr).mpr
  linarith only [hz i]

lemma endpoint_up (ht : Inside t) (hr : 0 < r) (h : t ≤ z)
    (hz : ∀ i, g.m * z i ≤ (1-r)*(g.m * t i) + r * (g.cap i : ℝ)) :
    Inside (endAt t z r) ∧ t ≤ endAt t z r := by
  have e (i) : t i ≤ endAt t z r i :=
    le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr (h i)) hr.le)
  refine ⟨fun i => ⟨(ht i).1.trans (e i), ?_⟩, e⟩
  unfold endAt
  rw [mul_add,← mul_div_assoc,← le_sub_iff_add_le',div_le_iff₀ hr]
  linarith only [hz i]

namespace Feas
variable (hy : g.Feas y)
include hy

lemma down (k : Bool) (ht : Inside t) (hr : 0 < r) (hr' : r ≤ 1) (h : z ≤ t)
    (hz : ∀ i, (1-r)*t i ≤ z i) :
    (1-r)*table y k t ≤ table y k z := by
  obtain ⟨hu,he⟩ := endpoint_down ht hr h hz
  have hseg := hy.chord k hu ht he (r := 1-r)
    ⟨sub_nonneg.mpr hr',sub_le_self _ hr.le⟩
  rw [segment_swap,endAt_segment _ _ hr] at hseg
  exact (le_add_of_nonneg_left (mul_nonneg (by linarith) (hy.interp_U_nonneg k hu))).trans hseg

lemma up (k : Bool) (ht : Inside t) (hr : 0 < r) (hr' : r ≤ 1) (h : t ≤ z)
    (hz : ∀ i, g.m * z i ≤ (1-r)*(g.m * t i) + r * (g.cap i : ℝ)) :
    (1-r)*table y k t ≤ table y k z := by
  obtain ⟨hu,he⟩ := endpoint_up ht hr h hz
  have hseg := hy.chord k ht hu he (r := r) ⟨hr.le,hr'⟩
  rw [endAt_segment _ _ hr] at hseg
  exact (le_add_of_nonneg_right (mul_nonneg hr.le (hy.interp_U_nonneg k hu))).trans hseg

lemma move (k : Bool) (ht : Inside t) (hz : Inside z)
    (hr : 0 < r) (hr' : r ≤ 1) (hs : 0 < s) (hs' : s ≤ 1)
    (hl : ∀ i, (1-r)*t i ≤ z i)
    (hu : ∀ i, g.m * z i ≤ (1-s)*(g.m * t i) + s * (g.cap i : ℝ)) :
    (1-s)*(1-r)*table y k t ≤ table y k z := by
  have h₁ := hy.down k ht hr hr' (inf_le_left : t ⊓ z ≤ t) (fun i =>
    le_min (mul_le_of_le_one_left (ht i).1 (sub_le_self _ hr.le)) (hl i))
  have h₂ := hy.up k (ht.lesser hz) hs hs' inf_le_right (by
    intro i
    change _ ≤ (1-s)*((g.m : ℝ) * min (t i) (z i)) + _
    rcases le_total (t i) (z i) with e | e
    · rw [min_eq_left e]
      exact hu i
    rw [min_eq_right e]
    linarith only [mul_le_mul_of_nonneg_left (hz i).2 hs.le])
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hs')).trans h₂

lemma witness (hy' : Inside z) (hr : 0 < r) (hr' : r ≤ 1)
    (hplus : ∀ j, 1-r ≤ z (some (j,true))) (hminus : ∀ j, z (some (j,false)) ≤ r)
    (hb : z none ≤ r) : (1-r)^2 ≤ table y true z := by
  have hw : table y true (loc g.corner) = 1 := by
    rw [table,interp_node,U,ev_unit]
    exact hy.1
  have e (j : Fin g.d) : loc g.corner (some (j,true)) = 1 := by
    change ((Fin.last g.m).val : ℝ) / g.m = 1
    rw [Fin.val_last,div_self g.mpos.ne']
  have hm := hy.move true (loc_inside g.corner) hy' hr hr' hr hr' (by
    rintro (_ | ⟨j, _ | _⟩)
    · simpa [loc,corner] using (hy' none).1
    · simpa [loc,corner] using (hy' (some (j,false))).1
    rw [e,mul_one]
    exact hplus j) (by
    rintro (_ | ⟨j, _ | _⟩)
    · have hL : (1:ℝ) ≤ g.L := by exact_mod_cast (show 1 ≤ g.L by have := g.hL; omega)
      simp only [loc_scale,corner,Fin.val_zero,Nat.cast_zero,mul_zero,zero_add,cap,Nat.cast_mul]
      linarith only [mul_le_mul_of_nonneg_left hb g.mpos.le,
        mul_le_mul_of_nonneg_right hL (mul_nonneg hr.le g.mpos.le)]
    · simp only [loc_scale,corner,Fin.val_zero,Nat.cast_zero,mul_zero,zero_add,cap]
      rw [mul_comm r]
      exact mul_le_mul_of_nonneg_left (hminus j) g.mpos.le
    rw [e]
    have hq := (hy' (some (j,true))).2
    rw [cap] at hq ⊢
    linarith only [hq])
  simpa only [hw,mul_one,sq] using hm

end Feas
end Tight.FiniteLP.Mesh
#print axioms Tight.FiniteLP.Mesh.Feas.move
#print axioms Tight.FiniteLP.Mesh.Feas.witness
