import StageResidual
import PackRefine

/-! Project a packing of labels to the uniform mixture of its original sets.
Single-layer injectivity identifies each projected indicator with a fiber size. -/
namespace Tight.Packing
open Finset
variable {I G J : Type} [DecidableEq I] [DecidableEq G] [DecidableEq J]
  {P : Finset G → Prop} (π : I → G) (U : Layers I J)

def layerMix (a : ℚ) (l : List J) : Mixture G :=
  l.map fun j => (a,(U j).image π)

omit [DecidableEq I] [DecidableEq J] in
theorem layerMix_total (a : ℚ) (l : List J) :
    total (layerMix π U a l) = (l.length:ℚ) * a := by
  induction l with
  | nil => simp [layerMix,total]
  | cons j l ih =>
    change a + total (layerMix π U a l) = _
    rw [ih,List.length_cons,Nat.cast_add,Nat.cast_one]
    ring

omit [DecidableEq I] in
lemma layerMix_coord (a : ℚ) (l : List J) (hl : l.Nodup) (e : G) :
    coord (layerMix π U a l) e =
      ((∑ j ∈ l.toFinset, if e ∈ (U j).image π then 1 else 0 : ℕ):ℚ) * a := by
  induction l with
  | nil => simp [layerMix,coord]
  | cons j l ih =>
    obtain ⟨hj,hl⟩ := List.nodup_cons.mp hl
    change (if e ∈ (U j).image π then a else 0) + coord (layerMix π U a l) e = _
    rw [ih hl,List.toFinset_cons,sum_insert (by simpa using hj : j ∉ l.toFinset)]
    split <;> simp [add_mul]

omit [DecidableEq I] [DecidableEq J] in
lemma layer_fiber {A : Finset I} (ha : single π P A) (e : G) :
    (A.filter (fun i => π i = e)).card = if e ∈ A.image π then 1 else 0 := by
  have hi : Set.InjOn π ↑(A.filter fun i => π i = e) :=
    (card_image_iff.mp ha.1).mono (show (↑(A.filter fun i => π i = e) : Set I) ⊆ ↑A
      from filter_subset _ _)
  rw [← card_image_of_injOn hi]
  split
  · rename_i he
    obtain ⟨i,hi',rfl⟩ := mem_image.mp he
    have eq : (A.filter (fun k => π k = π i)).image π = {π i} := by
      apply Subset.antisymm
      · intro y hy
        obtain ⟨k,hk,rfl⟩ := mem_image.mp hy
        exact mem_singleton.mpr (mem_filter.mp hk).2
      exact singleton_subset_iff.mpr (mem_image_of_mem π (mem_filter.mpr ⟨hi',rfl⟩))
    rw [eq,card_singleton]
  · rename_i he
    rw [card_eq_zero]
    apply eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hx
    exact he (mem_image.mpr ⟨k, (mem_filter.mp hk).1, (mem_filter.mp hk).2⟩)

omit [DecidableEq J] in
theorem layerMix_valid [Fintype J] {A : Finset I} (hp : Packed (single π P) A U)
    {a : ℚ} (ha : 0 < a) (l : List J) : Valid P (layerMix π U a l) := by
  intro z hz
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hz
  exact ⟨ha,(hp.ind j).2⟩

theorem layerMix_fiber [Fintype I] [Fintype J] {A : Finset I}
    (hp : Packed (single π P) A U) (a : ℚ) (l : List J) (hl : Sampling.Full l) (e : G) :
    coord (layerMix π U a l) e = ((A.filter fun i => π i = e).card:ℚ) * a := by
  have hfull : l.toFinset = univ := by ext j; simp [hl.2 j]
  rw [layerMix_coord π U a l hl.1,hfull]
  let S := univ.filter (fun i => π i = e)
  have he (X : Finset I) : S ∩ X = X.filter fun i => π i = e := by
    ext i
    simp [S,and_comm]
  have hc := hp.tally S
  simp_rw [he] at hc
  conv_rhs => rw [← hc]
  congr 2
  exact sum_congr rfl (fun j _ => (layer_fiber π (hp.ind j) e).symm)

end Tight.Packing
#print axioms Tight.Packing.layerMix_fiber
#print axioms Tight.Packing.layerMix_valid
