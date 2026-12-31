import PackResidual
import ProductStage
import Densities

namespace Tight.FiniteLP.Stage
open Finset Tight.Packing
variable {I : Type} [DecidableEq I] [Fintype I] (s : Stage) (u : Point I)

abbrev Label (I : Type) := I × Option (Fin s.M)

def slotCount (j : Fin s.g.d) : ℕ := ⌊(s.M:ℚ)*s.g.p j⌋₊

lemma slot_eq (j : Fin s.g.d) :
    (s.slotCount j:ℝ) = s.M * (s.g.p j:ℝ) ∧ s.slotCount j < s.M := by
  obtain ⟨k,_,hk,he⟩ := Certificate.count_of_ratio _ (s.g.hp j).1 (s.g.hp j).2
    s.M_pos (s.M_integral j)
  have hp : (0:ℝ) < s.M := by exact_mod_cast s.M_pos
  have hh : (s.M:ℝ)*(s.g.p j:ℝ) = k := by rw [← he,mul_div_cancel₀ _ hp.ne']
  have he' : (s.M:ℚ)*s.g.p j = k := by exact_mod_cast hh
  rw [slotCount,he',Nat.floor_natCast]
  exact ⟨hh.symm,hk⟩

def optLabel : I ↪ s.Label I := ⟨fun i => (i,none),fun _ _ h => congrArg Prod.fst h⟩
def fixedLabel (i : I) : Fin s.M ↪ s.Label I :=
  ⟨fun j => (i,some j),fun _ _ h => Option.some.inj (congrArg Prod.snd h)⟩

def slots (i : I) : ℕ :=
  if s.dense (u.x i) then s.slotCount (s.idx (u.x i)) else 0

def bundle (i : I) : Finset (s.Label I) :=
  (univ.filter (fun j : Fin s.M => j.val < s.slots u i)).map (s.fixedLabel i)

def reserve : Finset (s.Label I) := univ.biUnion (s.bundle u)

def sparseSet : Finset I := univ.filter (fun i => s.sparse (u.x i))

noncomputable def weight : s.Label I → ℝ
  | (i,none) => (s.M:ℝ)*u.real i
  | (_,some _) => 1

lemma mem_bundle (i k : I) (b : Option (Fin s.M)) :
    (k,b) ∈ s.bundle u i ↔ k = i ∧ ∃ j, b = some j ∧ j.val < s.slots u i := by
  simp only [bundle,mem_map,mem_filter,mem_univ,true_and,fixedLabel,
    Function.Embedding.coeFn_mk,Prod.mk.injEq]
  constructor
  · rintro ⟨j,hj,rfl,rfl⟩
    exact ⟨rfl,j,rfl,hj⟩
  rintro ⟨rfl,j,rfl,hj⟩
  exact ⟨j,hj,rfl,rfl⟩

lemma mem_reserve (i : I) (b : Option (Fin s.M)) :
    (i,b) ∈ s.reserve u ↔ ∃ j, b = some j ∧ j.val < s.slots u i := by
  simp [reserve,mem_bundle]

lemma optional_outside (i : I) : s.optLabel i ∉ s.reserve u := by
  change (i,none) ∉ _
  simp [mem_reserve]

lemma reserve_weight (z : s.Label I) (hz : z ∈ s.reserve u) : s.weight u z = 1 := by
  rcases z with ⟨i,_|j⟩
  · exact (s.optional_outside u i hz).elim
  rfl

lemma slots_le (i : I) : s.slots u i ≤ s.M := by
  unfold slots
  split
  · exact (s.slot_eq _).2.le
  exact Nat.zero_le _

lemma bundle_mass (i : I) : (∑ z ∈ s.bundle u i, s.weight u z) = (s.slots u i:ℝ) := by
  rw [bundle,sum_map]
  change (∑ _j ∈ univ.filter (fun j : Fin s.M => j.val < s.slots u i), (1:ℝ)) = _
  rw [sum_const,nsmul_eq_mul,mul_one,Fin.card_filter_val_lt,min_eq_right (s.slots_le u i)]

end Tight.FiniteLP.Stage
#print axioms Tight.FiniteLP.Stage.bundle_mass
