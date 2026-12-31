import ExecMajor

/-! A union bound for the greedy code in §5. For a prescribed set of
equal letters, the remaining letters determine a word uniquely. -/
namespace Tight.Fair
open Finset
variable {n r m h : ℕ}

abbrev CodeWord (r m : ℕ) := Fin r → Fin m

def matchSet (x y : CodeWord r m) : Finset (Fin r) := univ.filter fun i => x i = y i

lemma matchSet_comm (x y : CodeWord r m) : matchSet x y = matchSet y x := by
  ext i
  simp [matchSet,eq_comm]

def hits (x : CodeWord r m) (S : Finset (Fin r)) :=
  univ.filter fun y : CodeWord r m => S ⊆ matchSet x y

theorem hits_card (x : CodeWord r m) (S : Finset (Fin r)) :
    (hits x S).card ≤ m^(r-S.card) := by
  let g : ↥(hits x S) → (↥(Sᶜ) → Fin m) := fun y i => y.val i
  have hg : Function.Injective g := by
    intro y z he
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ S
    · have hy : x i = y.val i := (mem_filter.mp ((mem_filter.mp y.property).2 hi)).2
      have hz : x i = z.val i := (mem_filter.mp ((mem_filter.mp z.property).2 hi)).2
      exact hy.symm.trans hz
    exact congrFun he ⟨i,mem_compl.mpr hi⟩
  simpa [Fintype.card_fun,card_compl] using Fintype.card_le_of_injective g hg

def tooClose (h : ℕ) (x : CodeWord r m) :=
  univ.filter fun y : CodeWord r m => h ≤ (matchSet x y).card

theorem tooClose_card (h : ℕ) (x : CodeWord r m) :
    (tooClose h x).card ≤ 2^r * m^(r-h) := by
  let F := (univ : Finset (Finset (Fin r))).filter (fun S => S.card = h)
  have hs : tooClose h x ⊆ F.biUnion (hits x) := by
    intro y hy
    obtain ⟨S,he,hc⟩ := exists_subset_card_eq (mem_filter.mp hy).2
    exact mem_biUnion.mpr ⟨S,mem_filter.mpr ⟨mem_univ _,hc⟩,
      mem_filter.mpr ⟨mem_univ _,he⟩⟩
  have hf : F.card ≤ 2^r := by simpa [Fintype.card_finset] using card_le_univ F
  calc
    _ ≤ ∑ S ∈ F, (hits x S).card := (card_le_card hs).trans card_biUnion_le
    _ ≤ ∑ _S ∈ F, m^(r-h) := sum_le_sum fun S hS => by
      simpa only [(mem_filter.mp hS).2] using hits_card x S
    _ ≤ _ := by
      rw [sum_const,smul_eq_mul]
      exact Nat.mul_le_mul_right _ hf

/-- Every partial assignment admits another word, even if it has repetitions. -/
theorem fresh_codeword (hcount : n*(2^r * m^(r-h)) < m^r)
    (c : Fin n → CodeWord r m) (F : Finset (Fin n)) :
    ∃ y : CodeWord r m, ∀ i ∈ F, (matchSet (c i) y).card < h := by
  let B := F.biUnion (fun i => tooClose h (c i))
  have hb : B.card < (univ : Finset (CodeWord r m)).card := by
    calc
      _ ≤ ∑ i ∈ F, (tooClose h (c i)).card := card_biUnion_le
      _ ≤ ∑ _i ∈ F, 2^r * m^(r-h) := sum_le_sum fun i _ => tooClose_card h (c i)
      _ ≤ n*(2^r*m^(r-h)) := by
        rw [sum_const,smul_eq_mul]
        exact Nat.mul_le_mul_right _ (by simpa using card_le_univ F)
      _ < m^r := hcount
      _ = _ := by simp [CodeWord,Fintype.card_fun]
  obtain ⟨y,_,hy⟩ := exists_mem_notMem_of_card_lt_card hb
  refine ⟨y,fun i hi => lt_of_not_ge fun he => hy ?_⟩
  exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨mem_univ _,he⟩⟩

end Tight.Fair
#print axioms Tight.Fair.hits_card
#print axioms Tight.Fair.tooClose_card
#print axioms Tight.Fair.fresh_codeword
