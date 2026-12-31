import GridEndpoints

/-! 第 8.3 节的平移夹逼。每次平移后独立向下取整，无需平移量是整格。 -/
noncomputable section
namespace Tight.FiniteLP.Mesh

variable {g : Mesh} {a b : g.Node} {t z : g.Space} {i : g.Axis} {ℓ σ : ℝ}

def Paired (t : g.Space) := ∀ j, t (some (j,true)) = t (some (j,false))
def translate (t : g.Space) (r : ℝ) : g.Space := fun i => t i + r

lemma paired_base (ht : Paired t) : g.Diagonal (baseNode t) := by
  intro j
  apply Fin.ext
  simp [baseNode,cap,ht j]

def indexAt (t : g.Space) (ht : Paired t) (r : ℝ) : g.Diag :=
  ⟨baseNode (translate t r),paired_base (fun j => by simp [translate,ht j])⟩

def Around (t : g.Space) (ℓ : ℝ) : Prop :=
  ∀ i, ℓ ≤ t i ∧ t i + ℓ ≤ g.wall i

lemma Around.inside (h : Around t ℓ) {r : ℝ} (hr : |r| ≤ ℓ) : Inside (translate t r) := by
  intro j
  obtain ⟨h₁,h₂⟩ := h j
  obtain ⟨h₃,h₄⟩ := abs_le.mp hr
  unfold translate
  exact ⟨by linarith, (le_div_iff₀' g.mpos).mp ((add_le_add le_rfl h₄).trans h₂)⟩

lemma le_of_loc (h : loc a i ≤ loc b i) : a i ≤ b i := by
  have e := mul_le_mul_of_nonneg_left h g.mpos.le
  rw [loc_scale,loc_scale] at e
  exact Fin.le_def.mpr (Nat.cast_le.mp e)

lemma lt_of_loc (h : loc a i < loc b i) : a i < b i := by
  have e := mul_lt_mul_of_pos_left h g.mpos
  rw [loc_scale,loc_scale] at e
  exact Fin.lt_def.mpr (Nat.cast_lt.mp e)

lemma Cell.distance (h : Cell a t) (i : g.Axis) :
    t i - g.h ≤ loc a i ∧ loc a i ≤ t i := by
  have he := h.close (z := a) (fun _ => .inl rfl) i
  exact ⟨by linarith only [(abs_le.mp he).1], h.lower_face rfl⟩

/-- P、Y、N' 对应于所有参数同时位移 −ℓ、0、+ℓ 再取整。 -/
structure Sandwich (p v n : g.Diag) (a : g.Node) : Prop where
  pv : ∀ i, p.val i < v.val i
  vn : ∀ i, v.val i < n.val i
  pa : p.val ≤ a
  an : ∀ i, g.step a i i ≤ n.val i

lemma sandwich (ht : Paired t) (ha : Around t ℓ)
    (hs : 0 ≤ σ) (he : σ + 2*g.h ≤ ℓ)
    (hz : ∀ i, |z i - t i| ≤ σ) (hc : Cell a z) :
    Sandwich (indexAt t ht (-ℓ)) (indexAt t ht 0) (indexAt t ht ℓ) a := by
  have hh := g.h_pos
  have hp := (ha.inside (r := -ℓ) (by rw [abs_neg,abs_of_nonneg (by linarith : 0 ≤ ℓ)])).cell
  have hv := (ha.inside (r := 0) (by rw [abs_zero]; linarith)).cell
  have hn := (ha.inside (r := ℓ) (by rw [abs_of_nonneg (by linarith : 0 ≤ ℓ)])).cell
  constructor
  · intro i
    apply lt_of_loc
    have e := (hp.distance i).2
    have f := (hv.distance i).1
    unfold translate at e f
    exact e.trans_lt (lt_of_lt_of_le (by linarith) f)
  · intro i
    apply lt_of_loc
    have e := (hv.distance i).2
    have f := (hn.distance i).1
    unfold translate at e f
    exact e.trans_lt (lt_of_lt_of_le (by linarith) f)
  · intro i
    apply le_of_loc
    have e := (hp.distance i).2
    unfold translate at e
    exact e.trans (le_trans (by linarith only [(abs_le.mp (hz i)).1,he,hh]) (hc.distance i).1)
  · intro i
    apply le_of_loc
    have f := (hn.distance i).1
    unfold translate at f
    have eq : loc (g.step a i) i = loc a i + g.h := by
      unfold loc h
      rw [step_at (hc i).1,Nat.cast_add,Nat.cast_one,add_div]
    rw [eq]
    exact le_trans (by linarith only [(hc.distance i).2,(abs_le.mp (hz i)).2,he]) f

namespace Sandwich
variable {p v n : g.Diag} (hs : Sandwich p v n a) {y : g.Var → ℝ}
include hs

lemma interval (hy : g.Feas y) (hc : Cell a z) (i : g.Axis) :
    ev (g.s n i) y ≤ partialCell a z (fun x => ev (g.U false x) y) i ∧
    partialCell a z (fun x => ev (g.U false x) y) i ≤ ev (g.s p i) y := by
  apply partial_between hc
  intro b hb he
  have ha : a ≤ b := by
    intro j
    rcases hb j with e | e
    · rw [e]
    rw [e]
    exact (lt_step (hc j).1).le j
  have hn : b ≤ n.val := by
    intro j
    rcases hb j with e | e
    · rw [e]
      exact ((lt_step (hc j).1).le j).trans (hs.an j)
    rw [e]
    exact hs.an j
  have hi : b i < n.val i := by
    rw [he]
    apply lt_of_lt_of_le _ (hs.an i)
    exact Fin.lt_def.mpr (by rw [step_at (hc i).1]; omega)
  have hp : 0 < (n.val i).val := Nat.zero_lt_of_lt hi
  rw [← ev_slope]
  exact ⟨(hy.upper hp).trans (hy.dr false (le_prev hn hi) (edge_prev hp)),
    (hy.dr false (hs.pa.trans ha) (edge_of_lt hi)).trans (hy.lower (edge_of_lt (hs.pv i)))⟩

lemma sparse (hy : g.Feas y) (hc : Cell a z) {θ : ℝ} (hθ : 1 ≤ θ) :
    interp (fun x => ev (g.D x) y) z -
      θ * partialCell a z (fun x => ev (g.U false x) y) none ≤
    ev (g.s p none) y - ev (g.s n none) y := by
  have hl : loc p.val ≤ z := by
    intro i
    have he : ((p.val i).val : ℝ) ≤ (a i).val := Nat.cast_le.mpr (Fin.le_def.mp (hs.pa i))
    exact (div_le_iff₀' g.mpos).mpr (he.trans (sub_nonneg.mp (hc i).2.1))
  have hd := hy.interp_D (loc_inside p.val) hc.inside hl
  rw [interp_node] at hd
  have hn := (hy.diff_nonneg _).trans (hy.sparse_bound n)
  exact sub_le_sub (hd.trans (hy.sparse_bound p))
    ((le_mul_of_one_le_left hn hθ).trans
      (mul_le_mul_of_nonneg_left (hs.interval hy hc none).1 (zero_le_one.trans hθ)))

lemma error (hy : g.Feas y) (hc : Cell a z) (i : g.Axis) :
    |partialCell a z (fun x => ev (g.U false x) y) i - ev (g.s v i) y| ≤
    ev (g.s p i) y - ev (g.s n i) y :=
  hy.partial_bracket hc (fun j => (hs.pv j).le) (fun j => (hs.vn j).le)
    (hs.pv i) (hs.vn i) hs.pa hs.an

end Sandwich
end Tight.FiniteLP.Mesh
#print axioms Tight.FiniteLP.Mesh.sandwich
#print axioms Tight.FiniteLP.Mesh.Sandwich.sparse
#print axioms Tight.FiniteLP.Mesh.Sandwich.error
