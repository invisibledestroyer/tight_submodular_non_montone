import Hardness

/-!
# The public constraint is a partition matroid

Each element is a triple (public block, replica, position). We give both
the independence axioms on queries and the corresponding statements for
ordinary finite subsets. Neither the partition nor its capacities use a
secret shift.
-/
noncomputable section
namespace Tight.Partition
open Hardness Submodular Finset

abbrev Ground (I S : Type) (m : ℕ) := I × Fin m × S

variable {I S : Type} {m : ℕ}

def count (q : Query I S m) (j : I) := ∑ i, (q j i).card
def total [Fintype I] (q : Query I S m) := ∑ j, count q j

def adjoin [DecidableEq I] [DecidableEq S] (q : Query I S m) (e : Ground I S m) :
    Query I S m := fun j i =>
  if j = e.1 ∧ i = e.2.1 then insert e.2.2 (q j i) else q j i

theorem ground_card (I S : Type) [Fintype I] [Fintype S] (m : ℕ) :
    Fintype.card (Ground I S m) = (Fintype.card I * Fintype.card S)*m := by
  simp only [Ground, Fintype.card_prod, Fintype.card_fin]
  ring

theorem ground_card_real (I S : Type) [Fintype I] [Fintype S] (m : ℕ) :
    (Fintype.card (Ground I S m) : ℝ) = Flat.blockSize I S * m := by
  rw [ground_card]
  simp [Flat.blockSize]

variable [Fintype S] [AddGroup S] {H : I → Finset S}

theorem capacities (H : I → Finset S) (q : Query I S m) :
    feasible H q ↔ ∀ j, count q j ≤ m * (H j).card := by
  cases m with
  | zero =>
    constructor
    · intro _ j
      simp [count]
    · intro _ j
      simpa [Blocks.visible] using (Blocks.density_bounds (H j)).1
  | succ n => exact feasible_iff H q (Nat.succ_pos n)

theorem empty (H : I → Finset S) (m : ℕ) :
    feasible H ((fun _ _ => ∅) : Query I S m) := by
  intro j
  simpa [Blocks.visible] using (Blocks.density_bounds (H j)).1

omit [AddGroup S] in
theorem downward {q r : Query I S m} (hr : feasible H r) (h : q ≤ r) : feasible H q :=
  fun j => (visible_mono (h j)).trans (hr j)

private theorem more_somewhere {α : Type} [Fintype α] {a b : α → ℕ}
    (h : ∑ i, a i < ∑ i, b i) : ∃ i, a i < b i := by
  by_contra! hn
  exact h.not_ge (sum_le_sum (fun i _ => hn i))

variable [DecidableEq I] [DecidableEq S]

omit [Fintype S] [AddGroup S] in
lemma count_adjoin (q : Query I S m) (e : Ground I S m)
    (he : e.2.2 ∉ q e.1 e.2.1) :
    count (adjoin q e) e.1 = count q e.1 + 1 := by
  have h (i : Fin m) : (adjoin q e e.1 i).card =
      (q e.1 i).card + if i = e.2.1 then 1 else 0 := by
    by_cases hi : i = e.2.1
    · simp [adjoin, hi, card_insert_of_notMem he]
    · simp [adjoin, hi]
  simp [count, h, sum_add_distrib]

variable [Fintype I]

/-- A larger independent set uses more positions in some public block,
and hence in some replica. That entire block still has room. -/
theorem augmentation {q r : Query I S m}
    (hq : feasible H q) (hr : feasible H r) (h : total q < total r) :
    ∃ e : Ground I S m, e.2.2 ∈ r e.1 e.2.1 ∧ e.2.2 ∉ q e.1 e.2.1 ∧
      feasible H (adjoin q e) := by
  obtain ⟨j,hj⟩ := more_somewhere (a := count q) (b := count r) h
  obtain ⟨i,hi⟩ := more_somewhere (a := fun i => (q j i).card) (b := fun i => (r j i).card) hj
  obtain ⟨s,hs,hs'⟩ := exists_mem_notMem_of_card_lt_card hi
  refine ⟨(j,i,s),hs,hs',(capacities _ _).mpr ?_⟩
  intro k
  by_cases hk : k = j
  · subst k
    rw [count_adjoin q (j,i,s) hs']
    exact (Nat.succ_le_of_lt hj).trans ((capacities _ _).mp hr j)
  · simpa [count, adjoin, hk] using (capacities _ _).mp hq k

/-! The encoding as ordinary finite sets. -/
def encode (q : Query I S m) : Finset (Ground I S m) :=
  univ.filter fun e => e.2.2 ∈ q e.1 e.2.1

def slices (A : Finset (Ground I S m)) : Query I S m :=
  fun j i => univ.filter fun s => (j,i,s) ∈ A

omit [AddGroup S] [DecidableEq I] in
@[simp] lemma mem_encode (q : Query I S m) (e : Ground I S m) :
    e ∈ encode q ↔ e.2.2 ∈ q e.1 e.2.1 := by simp [encode]

omit [AddGroup S] [Fintype I] in
@[simp] lemma mem_slices (A : Finset (Ground I S m)) (j : I) (i : Fin m) (s : S) :
    s ∈ slices A j i ↔ (j,i,s) ∈ A := by simp [slices]

omit [AddGroup S] in
@[simp] lemma encode_slices (A : Finset (Ground I S m)) : encode (slices A) = A := by
  ext ⟨j,i,s⟩
  simp

omit [AddGroup S] in
@[simp] lemma slices_encode (q : Query I S m) : slices (encode q) = q := by
  funext j i
  ext s
  simp

def subsets (I S : Type) [Fintype I] [Fintype S] [DecidableEq I] [DecidableEq S] (m : ℕ) :
    Query I S m ≃o Finset (Ground I S m) where
  toFun := encode
  invFun := slices
  left_inv := slices_encode
  right_inv := encode_slices
  map_rel_iff' := by
    intro q r
    change encode q ⊆ encode r ↔ q ≤ r
    constructor
    · intro h j i s hs
      exact (mem_encode r (j,i,s)).mp (h ((mem_encode q (j,i,s)).mpr hs))
    · intro h e he
      exact (mem_encode r e).mpr (h e.1 e.2.1 ((mem_encode q e).mp he))

omit [AddGroup S] [DecidableEq I] in
theorem card_encode (q : Query I S m) : (encode q).card = total q := by
  unfold encode
  rw [card_filter]
  simp only [Fintype.sum_prod_type]
  simp [total,count]

omit [AddGroup S] in
theorem encode_adjoin (q : Query I S m) (e : Ground I S m) :
    encode (adjoin q e) = insert e (encode q) := by
  rcases e with ⟨j,i,s⟩
  ext ⟨k,l,t⟩
  by_cases hk : k = j <;> by_cases hl : l = i <;> simp [adjoin,hk,hl]

/-- Precisely one capacity constraint for each fiber of the first projection. -/
theorem partition_iff (H : I → Finset S) (A : Finset (Ground I S m)) :
    feasible H (slices A) ↔ ∀ j, (A.filter fun e => e.1 = j).card ≤ m * (H j).card := by
  rw [capacities]
  apply forall_congr'
  intro j
  let b : Query I S m := fun k i => if k = j then slices A k i else ∅
  have hf : (A.filter fun e => e.1 = j) = encode b := by
    ext ⟨k,i,s⟩
    by_cases h : k = j <;> simp [b,h]
  have hc (k : I) : count b k = if k = j then count (slices A) k else 0 := by
    by_cases h : k = j <;> simp [count,b,h]
  rw [hf,card_encode]
  simp [total,hc]

/-- The three independent-set axioms on ordinary finite sets. -/
theorem partition_matroid (H : I → Finset S) (m : ℕ) :
    feasible H (slices (∅ : Finset (Ground I S m))) ∧
    (∀ A B : Finset (Ground I S m), A ⊆ B → feasible H (slices B) → feasible H (slices A)) ∧
    (∀ A B : Finset (Ground I S m), feasible H (slices A) → feasible H (slices B) →
      A.card < B.card → ∃ e ∈ B, e ∉ A ∧ feasible H (slices (insert e A))) := by
  refine ⟨?_,?_,?_⟩
  · have h : slices (∅ : Finset (Ground I S m)) = fun _ _ => ∅ := by
      funext j i
      ext s
      simp
    rw [h]
    exact empty H m
  · intro A B h hB
    exact downward hB ((subsets I S m).symm.monotone h)
  · intro A B hA hB h
    have hcard : total (slices A) < total (slices B) := by
      simpa only [← card_encode, encode_slices] using h
    obtain ⟨⟨j,i,s⟩,hb,ha,he⟩ := augmentation hA hB hcard
    refine ⟨(j,i,s), (mem_slices B j i s).mp hb, mt (mem_slices A j i s).mpr ha, ?_⟩
    have h' := encode_adjoin (slices A) (j,i,s)
    rw [encode_slices] at h'
    rw [← h', slices_encode]
    exact he

omit [AddGroup S] in
/-- Transporting a query oracle to ordinary finite sets preserves its values
and the two-set submodular inequality. -/
theorem valid_on_subsets {f : Query I S m → ℝ} (hf : valid f) :
    IsSubmodular (f ∘ slices) ∧ ∀ A, 0 ≤ f (slices A) := by
  let e := (subsets I S m).symm
  refine ⟨?_,fun _ => hf.2 _⟩
  change IsSubmodular (f ∘ e)
  intro A B
  simp only [Function.comp_apply, e.map_sup, e.map_inf]
  exact hf.1 _ _

end Tight.Partition
