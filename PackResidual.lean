import PackMass

namespace Tight.Packing
open Finset
variable {I J G : Type} [DecidableEq I] [Fintype J] [DecidableEq J] [DecidableEq G]
  {P : Finset G → Prop} {test : Finset G → Bool} {l : List (G × J)}
  (M : Independent P) (ht : ∀ Y, test Y = true ↔ P Y) (hl : ∀ z, z ∈ l)
  {e : I ↪ G} {H : Finset G} {S : Finset I} (hne : ∀ i, e i ∉ H)
  {w : G → ℝ} (hH : ∀ z ∈ H, w z = 1)
  (hc : ∀ Z ⊆ anchor e H S, (∑ i ∈ Z, w i) ≤ (Fintype.card J:ℝ)*rank test Z)

include M ht hl hH hc
lemma reserved : Can P J H := by
  apply (can_iff M ht hl H).mpr
  intro Z hZ
  have h := hc Z (hZ.trans subset_union_left)
  rw [sum_congr rfl (fun i hi => hH i (hZ hi)),sum_const,nsmul_eq_mul,mul_one] at h
  exact_mod_cast h

include hne
theorem residual_fits (hu : ∀ i ∈ S, w (e i) ≤ 1) :
    Fits (residual (Can P J) e H S) (fun i => if i ∈ S then w (e i) else 0) := by
  intro Y
  let X := anchor e H (Y ∩ S)
  have hu' : ∀ z ∈ X, w z ≤ 1 := by
    intro z hz
    rcases mem_union.mp hz with h|h
    · exact (hH _ h).le
    obtain ⟨i,hi,rfl⟩ := mem_map.mp h
    exact hu i (mem_inter.mp hi).2
  have hm := mass_cut M ht hl X w hu' (fun Z hz =>
    hc Z (hz.trans (anchor_mono e H inter_subset_right)))
  obtain ⟨hs,hp,_⟩ := pack_spec test l X M ht hl
  obtain ⟨A,ha,hA,he⟩ := anchor_completion (can_matroid M ht hl)
    (reserved M ht hl hH hc) hne (B := (pack test l X).1) ⟨_,hp⟩ hs
  refine ⟨A,ha.trans inter_subset_left,⟨ha.trans inter_subset_right,hA⟩,?_⟩
  have hd : Disjoint H ((Y ∩ S).map e) := by
    rw [disjoint_left]
    intro z hz hz'
    obtain ⟨i,_,rfl⟩ := mem_map.mp hz'
    exact hne i hz
  have hh : (∑ z ∈ H, w z) = H.card := by
    rw [sum_congr rfl hH,sum_const,nsmul_eq_mul,mul_one]
  have hh' := hm.trans (Nat.cast_le (α := ℝ) |>.mpr he)
  rw [show X = H ∪ (Y ∩ S).map e from rfl, sum_union hd,hh,sum_map,
    Nat.cast_add] at hh'
  rw [← sum_filter,filter_mem_eq_inter]
  exact le_of_add_le_add_left hh'

end Tight.Packing
#print axioms Tight.Packing.reserved
#print axioms Tight.Packing.residual_fits
