import StagePackedLayers

/-! The feasible dominating point for the short and long diagonals of §6.1. -/
namespace Tight.FiniteLP.Stage
open Finset Tight.Packing Tight.Sampling Tight.Compare
variable {I : Type} [DecidableEq I] (s : Stage) (u : Point I)

def packedRate (W : Finset I) (i : I) : ℚ :=
  if s.dense (u.x i) then s.g.p (s.idx (u.x i))
  else if i ∈ W then 1/(s.M:ℚ) else 0

def packedPoint (W : Finset I) : Point I where
  x := s.packedRate u W
  lo i := by
    unfold packedRate
    split
    · exact (s.g.hp _).1.le
    split
    · exact div_nonneg zero_le_one s.Mq.le
    exact le_rfl
  hi i := by
    unfold packedRate
    split
    · exact (s.g.hp _).2.le
    split
    · exact s.threshold_lt.le.trans s.c.property.2.le
    exact zero_le_one

variable [Fintype I]

def packedLabels (W : Finset I) := anchor s.optLabel (s.reserve u) W

lemma packed_fiber (W : Finset I) (i : I) :
    ((s.packedLabels u W).filter fun z => z.1 = i).card =
      s.slots u i + (if i ∈ W then 1 else 0) := by
  have hb : (s.bundle u i).card = s.slots u i := by
    rw [bundle,card_map,Fin.card_filter_val_lt,min_eq_right (s.slots_le u i)]
  have he : (s.packedLabels u W).filter (fun z => z.1 = i) =
      if i ∈ W then insert (i,none) (s.bundle u i) else s.bundle u i := by
    ext ⟨k,b⟩
    by_cases h : k = i
    · subst k
      by_cases hi : i ∈ W <;>
        simp [hi,packedLabels,anchor,optLabel,mem_reserve,mem_bundle,or_comm,eq_comm]
    split <;> simp [h,mem_bundle]
  have hno : (i,none) ∉ s.bundle u i := by simp [mem_bundle]
  rw [he]
  split <;> simp [hb,card_insert_of_notMem hno]

lemma packed_rate_eq {W : Finset I} (hs : W ⊆ s.sparseSet u) (i : I) :
    (((s.packedLabels u W).filter fun z => z.1 = i).card:ℚ) * (1/s.M) =
      s.packedRate u W i := by
  rw [s.packed_fiber,packedRate,slots]
  by_cases h : s.dense (u.x i)
  · have hi : i ∉ W := fun hi => s.exclusive (mem_filter.mp (hs hi)).2 h
    have he : (s.slotCount (s.idx (u.x i)):ℚ) = s.M * s.g.p (s.idx (u.x i)) := by
      exact_mod_cast (s.slot_eq (s.idx (u.x i))).1
    simp only [if_pos h,if_neg hi,add_zero,he]
    have hm := s.Mq
    field_simp
  simp only [if_neg h,zero_add]
  split <;> simp

variable [Encodable I]

def packedMixture (test : Finset I → Bool) (W : Finset I) : Mixture I :=
  let U := (pack (singleTest Prod.fst test) (s.edges I) (s.packedLabels u W)).2
  layerMix Prod.fst U (1/s.M) (List.finRange s.M)

variable {P : Finset I → Prop} {test : Finset I → Bool} {W : Finset I}
  (M : Independent P) (ht : ∀ Y, test Y = true ↔ P Y) (hw : s.res u P W)
include M ht hw

theorem packed_spec :
    Valid P (s.packedMixture u test W) ∧ total (s.packedMixture u test W) = 1 ∧
      (s.packedMixture u test W).length = s.M ∧
      ∀ i, coord (s.packedMixture u test W) i = s.packedRate u W i := by
  let U := (pack (singleTest Prod.fst test) (s.edges I) (s.packedLabels u W)).2
  have hU : Packed (single Prod.fst P) (s.packedLabels u W) U :=
    packed_output (single_matroid Prod.fst M) (singleTest_spec Prod.fst ht)
      (l := s.edges I) (fun z => Encodable.mem_sortedUniv z) hw.2
  have hfull : Full (List.finRange s.M) := ⟨List.nodup_finRange s.M,by simp⟩
  refine ⟨layerMix_valid Prod.fst U hU (div_pos one_pos s.Mq) _,?_,?_,?_⟩
  · simp only [packedMixture,layerMix_total,List.length_finRange]
    exact mul_div_cancel₀ _ s.Mq.ne'
  · simp [packedMixture,layerMix]
  intro i
  exact (layerMix_fiber Prod.fst U hU _ _ hfull i).trans (s.packed_rate_eq u hw.1 i)

/-- Apply exact exchange rounding to a downward refinement of the M layers.
Only the existence proof for the uniform bound uses the randomized walk. -/
theorem packed_bounded {l : List I} (hl : Full l)
    {f : Finset I → ℝ} (hf : Submodular f)
    {V : ℝ} (ho : ∀ U, P U → f U ≤ V) :
    (s.packedPoint u W).Bounded l f V := by
  obtain ⟨hv,htot,_,he⟩ := s.packed_spec u M ht hw
  let c : Combo P := ⟨s.packedMixture u test W,hv,htot⟩
  let E : Exec.Env I ℝ := ⟨test,f⟩
  intro y hy
  apply bounded M (E := E) ht hl hf ho c y
  intro i
  change 0 ≤ y i ∧ y i ≤ coord (s.packedMixture u test W) i
  rw [he]
  exact hy i

end Tight.FiniteLP.Stage
#print axioms Tight.FiniteLP.Stage.packed_spec
#print axioms Tight.FiniteLP.Stage.packed_bounded
