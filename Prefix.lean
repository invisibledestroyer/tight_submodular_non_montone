import Pass
import Mathlib.Tactic.Tauto
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Max

/-! Submodular estimates for §§6.3, 6.5, 6.6 and 7.2. -/
namespace Tight.Compare
open Finset
variable {I J : Type*} [DecidableEq I]

/-- The finite-set submodular inequality in terms of union and intersection. -/
def Submodular (f : Finset I → ℝ) : Prop :=
  ∀ A B, f (A ∪ B) + f (A ∩ B) ≤ f A + f B

section Omission
variable {f : Finset I → ℝ} (O : Finset I) (Q : J → Finset I)

/-- The disjoint-band bound before using nonnegativity of the remainder. -/
theorem omitted_partial (hf : Submodular f)
    (hdis : ∀ j k, j ≠ k → Disjoint (Q j) (Q k)) (s : Finset J) :
    (∑ j ∈ s, (f O - f (O \ Q j))) ≤ f O - f (O \ s.biUnion Q) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    have hu : (O \ Q j) ∪ (O \ s.biUnion Q) = O := by
      ext i
      simp only [mem_union, mem_sdiff]
      constructor
      · rintro (ha | ha) <;> exact ha.1
      · intro hi
        by_cases h : i ∈ Q j
        · right
          refine ⟨hi, ?_⟩
          intro h'
          obtain ⟨k, hk, hik⟩ := mem_biUnion.mp h'
          have hne : j ≠ k := by
            rintro rfl
            exact hj hk
          exact disjoint_left.mp (hdis j k hne) h hik
        · exact Or.inl ⟨hi, h⟩
    have hi : (O \ Q j) ∩ (O \ s.biUnion Q) = O \ (insert j s).biUnion Q := by
      ext i
      simp only [biUnion_insert, mem_inter, mem_sdiff, mem_union, not_or]
      exact ⟨fun h => ⟨h.1.1, h.1.2, h.2.2⟩,
             fun h => ⟨⟨h.1, h.2.1⟩, ⟨h.1, h.2.2⟩⟩⟩
    have ht := hf (O \ Q j) (O \ s.biUnion Q)
    rw [hu, hi] at ht
    rw [sum_insert hj]
    linarith only [ht, ih]

/-- This discharges the omitted-band hypothesis of both averaging theorems. -/
theorem omitted_bands [Fintype J] (hf : Submodular f) (hn : ∀ A, 0 ≤ f A)
    (hdis : ∀ j k, j ≠ k → Disjoint (Q j) (Q k)) :
    (∑ j, (f O - f (O \ Q j))) ≤ f O :=
  (omitted_partial O Q hf hdis univ).trans (sub_le_self _ (hn _))

/-- When the pass comparators are the optima restricted by each omitted
band, their losses and the aggregate reward bound follow from set data. -/
theorem Scheme.of_submodular [Fintype J] {η αStar value : ℝ} (P : J → Pass I)
    (hf : Submodular f) (hn : ∀ A, 0 ≤ f A)
    (hdis : ∀ j k, j ≠ k → Disjoint (Q j) (Q k))
    (hcmp : ∀ j, (P j).cmp = f (O \ Q j)) (hr : ∀ j, (P j).reward ≤ value)
    (hη : 0 ≤ η) (h4 : 4 * η ≤ 1) (ha : 0 ≤ αStar) (ha1 : αStar ≤ 1)
    (hmin : ∀ j, αStar ≤ (P j).α) (hmany : 1 ≤ η * Fintype.card J) :
    Scheme P η αStar (f O) value := by
  refine ⟨hη, h4, ha, ha1, hn O, hmin, ?_, ?_, hmany, ?_, ?_⟩
  · intro j
    rw [hcmp j]
    exact hn _
  · by_contra! hc
    linarith only [hmany, mul_nonpos_of_nonneg_of_nonpos hη hc]
  · simpa only [hcmp] using omitted_bands O Q hf hn hdis
  · have h := sum_le_sum (s := univ) (fun j _ => hr j)
    simpa only [sum_const, card_univ, nsmul_eq_mul] using h

end Omission

section Prefix
variable {f : Finset I → ℝ} {g x : I → ℝ} {A : Finset I} {l : List I}

/-- g gives the successive gains when adding the ordered list to A.
Every item appears at most once. -/
def PrefixGains (f : Finset I → ℝ) (g : I → ℝ) (A : Finset I) : List I → Prop
  | [] => True
  | i :: tail => i ∉ tail.toFinset ∧ g i = f (insert i A) - f A ∧
      PrefixGains f g (insert i A) tail

/-- All gains telescope to the value difference along the full list. -/
theorem prefix_total (hg : PrefixGains f g A l) :
    ∑ i ∈ l.toFinset, g i = f (A ∪ l.toFinset) - f A := by
  induction l generalizing A with
  | nil => simp
  | cons i tail ih =>
    rw [PrefixGains] at hg
    rw [List.toFinset_cons, sum_insert hg.1, hg.2.1, ih hg.2.2]
    have hu : A ∪ insert i tail.toFinset = insert i A ∪ tail.toFinset := by
      ext u
      simp only [mem_union, mem_insert]
      tauto
    rw [hu]
    ring

/-- Greedy prefix gains provide one simultaneous lower minorant for all subsets. -/
theorem prefix_upper (hf : Submodular f) (hg : PrefixGains f g A l)
    (U : Finset I) (hU : U ⊆ l.toFinset) :
    ∑ i ∈ U, g i ≤ f (A ∪ U) - f A := by
  induction l generalizing A U with
  | nil =>
    simp only [List.toFinset_nil, subset_empty] at hU
    simp [hU]
  | cons i tail ih =>
    rw [PrefixGains] at hg
    rw [List.toFinset_cons] at hU
    by_cases hi : i ∈ U
    · have hs : U.erase i ⊆ tail.toFinset := by
        intro j hj
        exact (mem_insert.mp (hU (mem_erase.mp hj).2)).resolve_left (mem_erase.mp hj).1
      have ht := ih hg.2.2 (U.erase i) hs
      have hu : insert i A ∪ U.erase i = A ∪ U := by
        ext j
        simp only [mem_union, mem_insert, mem_erase]
        by_cases he : j = i
        · simp [he, hi]
        · simp [he]
      rw [hu] at ht
      rw [← add_sum_erase _ _ hi, hg.2.1]
      linarith only [ht]
    · have hs : U ⊆ tail.toFinset := by
        intro j hj
        have hne : j ≠ i := by
          rintro rfl
          exact hi hj
        exact (mem_insert.mp (hU hj)).resolve_left hne
      have ht := ih hg.2.2 U hs
      have hu : insert i A ∪ (A ∪ U) = insert i A ∪ U := by
        ext j
        simp only [mem_union, mem_insert]
        tauto
      have hn : insert i A ∩ (A ∪ U) = A := by
        ext j
        simp only [mem_inter, mem_union, mem_insert]
        by_cases hji : j = i
        · simp [hji, hi]
        · simp [hji]
          exact fun hj => Or.inl hj
      have hsub := hf (insert i A) (A ∪ U)
      rw [hu, hn] at hsub
      linarith only [ht, hsub]

/-- The two-sided dense chain estimate (6.5) before division by γ. -/
theorem prefix_sandwich (hf : Submodular f) (hg : PrefixGains f g ∅ l)
    (U : Finset I) (hU : U ⊆ l.toFinset) :
    f l.toFinset - f (l.toFinset \ U) ≤ ∑ i ∈ U, g i ∧
      ∑ i ∈ U, g i ≤ f U - f ∅ := by
  have hu := prefix_upper hf hg U hU
  have hc := prefix_upper hf hg (l.toFinset \ U) sdiff_subset
  have ht := prefix_total hg
  rw [empty_union] at hu hc ht
  have he := sum_sdiff hU (f := g)
  exact ⟨by linarith only [hc, ht, he], hu⟩

/-- Prefix threshold estimate for bounded nonnegative masses in decreasing
order. Only a lower bound on f is needed. With f(∅)=0, c=1/M and K=KV
this gives the top-row estimate of §§6.5 and 7.2. -/
theorem prefix_weighted {K c : ℝ}
    (hg : PrefixGains f g A l)
    (hlower : ∀ U, -K ≤ f U) (hc : 0 ≤ c)
    (hx : ∀ i ∈ l, 0 ≤ x i ∧ x i ≤ c)
    (hsort : l.Pairwise (fun i j => x j ≤ x i)) :
    -c * (f A + K) ≤ ∑ i ∈ l.toFinset, g i * x i := by
  induction l generalizing A c with
  | nil =>
    simp only [List.toFinset_nil, sum_empty]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc) (by linarith [hlower A])
  | cons i tail ih =>
    rw [PrefixGains] at hg
    obtain ⟨h0,h1⟩ := hx i List.mem_cons_self
    obtain ⟨hord,htail⟩ := List.pairwise_cons.mp hsort
    have ht := ih hg.2.2 h0
      (fun j hj => ⟨(hx j (List.mem_cons_of_mem i hj)).1, hord j hj⟩) htail
    rw [List.toFinset_cons, sum_insert hg.1, hg.2.1]
    have hm := mul_le_mul_of_nonneg_right h1
      (show 0 ≤ f A + K by linarith only [hlower A])
    linarith only [hm, ht]

/-- Both top row estimates with gains extended by zero. The top function
here already includes subtraction of its value at the empty set. -/
theorem top_estimates [Fintype I] {o : I → ℝ} {c K κ V : ℝ}
    (hf : Submodular f) (hzero : f ∅ = 0) (hg : PrefixGains f g ∅ l)
    (hsupp : ∀ i, i ∉ l.toFinset → g i = 0)
    (hlower : ∀ U, -K ≤ f U) (hc : 0 ≤ c)
    (hx : ∀ i ∈ l, 0 ≤ x i ∧ x i ≤ c)
    (hsort : l.Pairwise (fun i j => x j ≤ x i))
    (hscale : c * K ≤ κ * V) (O : Finset I)
    (ho : ∀ i, o i = if i ∈ O then 1 else 0) :
    (∑ i, g i * o i) ≤ f (l.toFinset ∩ O) ∧
      -(κ * V) ≤ ∑ i, g i * x i := by
  have restr : ∀ v : I → ℝ, (∑ i, g i * v i) = ∑ i ∈ l.toFinset, g i * v i := by
    intro v
    symm
    apply sum_subset (subset_univ _)
    intro i _ hi
    rw [hsupp i hi, zero_mul]
  rw [restr o, restr x]
  have hu := prefix_upper hf hg (l.toFinset ∩ O) inter_subset_left
  rw [empty_union, hzero, sub_zero] at hu
  have eq : (∑ i ∈ l.toFinset, g i * o i) = ∑ i ∈ l.toFinset ∩ O, g i := by
    have hi : l.toFinset ∩ O = l.toFinset.filter (fun i => i ∈ O) := by
      ext i
      simp
    rw [hi, sum_filter]
    apply sum_congr rfl
    intro i _
    by_cases hh : i ∈ O <;> simp [ho i, hh]
  have hw := prefix_weighted hg hlower hc hx hsort
  rw [hzero, zero_add] at hw
  exact ⟨eq.le.trans hu, by linarith only [hscale, hw]⟩

end Prefix
section Marginals
variable [Fintype J] {f : Finset I → ℝ} {w : J → ℝ}

/-- Inclusion probability for a finite random set. Independence is unnecessary. -/
noncomputable def marginal (w : J → ℝ) (Z : J → Finset I) (i : I) : ℝ :=
  ∑ j, if i ∈ Z j then w j else 0

/-- Sparse changes to a baseline retain at least 1-c of its value.
Peel off the element of largest marginal. The induction is the prefix
threshold argument, without choosing a tie-breaking order. -/
theorem sparse_changes (hf : Submodular f) (hn : ∀ U, 0 ≤ f U)
    (hw : ∀ j, 0 ≤ w j) (ht : ∑ j, w j = 1)
    (A s : Finset I) (Z : J → Finset I) (hs : ∀ j, Z j ⊆ s)
    {c : ℝ} (hc : 0 ≤ c) (hcap : ∀ i ∈ s, marginal w Z i ≤ c) :
    (1 - c) * f A ≤ ∑ j, w j * f (A ∪ Z j) := by
  induction s using Finset.strongInductionOn generalizing A Z c with
  | _ s ih =>
    rcases eq_empty_or_nonempty s with he | hne
    · have hz (j : J) : Z j = ∅ := subset_empty.mp (he ▸ hs j)
      simp only [hz, union_empty, ← sum_mul, ht, one_mul]
      linarith only [mul_nonneg hc (hn A)]
    obtain ⟨i, hi, hmax⟩ := exists_max_image s (marginal w Z) hne
    let W := fun j => (Z j).erase i
    have htgt : ∀ j, W j ⊆ s.erase i := fun j => erase_subset_erase i (hs j)
    have h0 : 0 ≤ marginal w Z i := sum_nonneg (fun j _ => by
      split
      · exact hw j
      · exact le_rfl)
    have hwcap (k) (hk : k ∈ s.erase i) : marginal w W k ≤ marginal w Z i := by
      obtain ⟨hki, hks⟩ := mem_erase.mp hk
      have he : marginal w W k = marginal w Z k := by
        apply sum_congr rfl
        intro j _
        have hm : k ∈ W j ↔ k ∈ Z j := by
          rw [show W j = (Z j).erase i by rfl, mem_erase]
          exact and_iff_right hki
        simp only [hm]
      rw [he]
      exact hmax k hks
    have step := ih (s.erase i) (erase_ssubset hi) (insert i A) W htgt h0 hwcap
    have hstep (j : J) : w j * f (insert i A ∪ W j) +
        (w j - (if i ∈ Z j then w j else 0)) * (f A - f (insert i A)) ≤
        w j * f (A ∪ Z j) := by
      have heq : insert i A ∪ W j = insert i A ∪ Z j := by
        ext u
        simp only [W, mem_union, mem_erase, mem_insert]
        tauto
      rw [heq]
      by_cases hj : i ∈ Z j
      · have hu : insert i A ∪ Z j = A ∪ Z j := by
          ext u
          simp only [mem_union, mem_insert]
          by_cases hu : u = i <;> simp [hu, hj]
        simp [hu, hj]
      · have hu : insert i A ∪ (A ∪ Z j) = insert i A ∪ Z j := by
          ext u
          simp only [mem_union, mem_insert]
          tauto
        have hi' : insert i A ∩ (A ∪ Z j) = A := by
          ext u
          simp only [mem_inter, mem_union, mem_insert]
          by_cases hu : u = i
          · simp [hu, hj]
          · simp [hu]
            exact fun h => Or.inl h
        have h := hf (insert i A) (A ∪ Z j)
        rw [hu, hi'] at h
        rw [if_neg hj, sub_zero]
        linarith only [mul_le_mul_of_nonneg_left h (hw j)]
    have hadd := sum_le_sum (s := univ) (fun j _ => hstep j)
    rw [sum_add_distrib, ← sum_mul, sum_sub_distrib, ht] at hadd
    unfold marginal at step hcap
    linarith only [hadd, step, mul_le_mul_of_nonneg_right (hcap i hi) (hn A)]

/-- For a finite distribution, losses from missing elements of O and
extraneous elements of Z add. This gives the witness estimate in §6.2
without any independence assumption. -/
theorem witness_marginals [Fintype I] (hf : Submodular f) (hn : ∀ U, 0 ≤ f U)
    (hw : ∀ j, 0 ≤ w j) (ht : ∑ j, w j = 1)
    (O : Finset I) (Z : J → Finset I) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hin : ∀ i ∈ O, 1 - a ≤ marginal w Z i)
    (hout : ∀ i, i ∉ O → marginal w Z i ≤ b) :
    (1 - a - b) * f O ≤ ∑ j, w j * f (Z j) := by
  let U := fun j => Z j \ O
  let T := fun j => O \ Z j
  have hU : ∀ i ∈ (univ : Finset I), marginal w U i ≤ b := by
    intro i _
    by_cases hi : i ∈ O
    · simpa [marginal, U, hi] using hb
    · simpa [marginal, U, hi] using hout i hi
  have hT : ∀ i ∈ (univ : Finset I), marginal w T i ≤ a := by
    intro i _
    by_cases hi : i ∈ O
    · have he : marginal w T i + marginal w Z i = 1 := by
        unfold marginal
        rw [← sum_add_distrib, ← ht]
        apply sum_congr rfl
        intro j _
        by_cases hj : i ∈ Z j <;> simp [T, hi, hj]
      linarith only [hin i hi, he]
    · simpa [marginal, T, hi] using ha
  have hAdd := sparse_changes hf hn hw ht O univ U (fun _ => subset_univ _) hb hU
  have hu (j : J) : O ∪ U j = O ∪ Z j := by
    ext i
    simp only [U, mem_union, mem_sdiff]
    tauto
  simp only [hu] at hAdd
  have hr : Submodular (fun A => f (O \ A)) := by
    intro A B
    have he : O \ A ∪ (O \ B) = O \ (A ∩ B) := by
      ext i
      simp only [mem_union, mem_inter, mem_sdiff]
      tauto
    have hg : (O \ A) ∩ (O \ B) = O \ (A ∪ B) := by
      ext i
      simp only [mem_union, mem_inter, mem_sdiff]
      tauto
    have h := hf (O \ A) (O \ B)
    rw [he, hg, add_comm] at h
    exact h
  have hDel := sparse_changes hr (fun _ => hn _) hw ht ∅ univ T
    (fun _ => subset_univ _) ha hT
  have hd (j : J) : O \ T j = O ∩ Z j := by
    ext i
    simp only [T, mem_inter, mem_sdiff]
    tauto
  simp only [sdiff_empty, empty_union, hd] at hDel
  have hs := sum_le_sum (s := univ)
    (fun j _ => mul_le_mul_of_nonneg_left (hf O (Z j)) (hw j))
  simp only [mul_add, sum_add_distrib, ← sum_mul, ht, one_mul] at hs
  linarith only [hAdd, hDel, hs]

/-- The two deterministic losses 2η and η and the factor q in (6.3). -/
theorem witness_deterministic [Fintype I] (hf : Submodular f) (hn : ∀ U, 0 ≤ f U)
    (hw : ∀ j, 0 ≤ w j) (ht : ∑ j, w j = 1)
    (O : Finset I) (Z : J → Finset I) {η q G : ℝ} (hη : 0 ≤ η)
    (h4 : 4 * η ≤ 1) (hq : 1 - η ≤ q) (hq1 : q ≤ 1) (hG : 0 ≤ G)
    (hin : ∀ i ∈ O, 1 - 2 * η ≤ marginal w Z i)
    (hout : ∀ i, i ∉ O → marginal w Z i ≤ η) :
    (1 - 4 * η) * f O ≤ (1 - q) * G + q * ∑ j, w j * f (Z j) := by
  have h := witness_marginals hf hn hw ht O Z
    (show 0 ≤ 2 * η by linarith only [hη]) hη hin hout
  have hpos : 0 ≤ q := by linarith only [h4, hq]
  have hm := mul_le_mul_of_nonneg_left h hpos
  have hs := mul_le_mul_of_nonneg_right hq
    (show 0 ≤ 1 - 2 * η - η by linarith only [h4])
  have hk : 1 - 4 * η ≤ q * (1 - 2 * η - η) := by
    linarith only [hs, sq_nonneg η]
  linarith only [hm, mul_le_mul_of_nonneg_right hk (hn O),
    mul_nonneg (sub_nonneg.mpr hq1) hG]

/-- The witness in §7.2 has no extraneous elements. -/
theorem witness_randomized [Fintype I] (hf : Submodular f) (hn : ∀ U, 0 ≤ f U)
    (hw : ∀ j, 0 ≤ w j) (ht : ∑ j, w j = 1)
    (O : Finset I) (Z : J → Finset I) {η : ℝ} (hη : 0 ≤ η)
    (hsub : ∀ j, Z j ⊆ O) (hin : ∀ i ∈ O, 1 - η ≤ marginal w Z i) :
    (1 - η) * f O ≤ ∑ j, w j * f (Z j) := by
  have hz : ∀ i, i ∉ O → marginal w Z i ≤ 0 := by
    intro i hi
    have hz' : ∀ j, i ∉ Z j := fun j h => hi (hsub j h)
    simp [marginal, hz']
  simpa only [sub_zero] using witness_marginals hf hn hw ht O Z hη le_rfl hin hz

/-- On a fixed realization, each element can be charged its marginal
at the initial set. No monotonicity or disjointness from Z is required. -/
theorem singleton_gains (hf : Submodular f) (Z T : Finset I) :
    f (Z ∪ T) - f Z ≤ ∑ i ∈ T, (f (insert i Z) - f Z) := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i T hi ih =>
    have hu : insert i Z ∪ (Z ∪ T) = Z ∪ insert i T := by
      ext u
      simp only [mem_union, mem_insert]
      tauto
    have he : insert i Z ∩ (Z ∪ T) = Z := by
      ext u
      simp only [mem_inter, mem_union, mem_insert]
      by_cases h : u = i
      · simp [h, hi]
      · simp [h]
        exact fun hz => Or.inl hz
    have h := hf (insert i Z) (Z ∪ T)
    rw [hu, he] at h
    rw [sum_insert hi]
    linarith only [ih, h]

/-- The sparse difference estimate immediately preceding (6.7).
m is the singleton gain in expectation, extended by zero off S. -/
theorem sparse_singletons [Fintype I] (hf : Submodular f) (hw : ∀ j, 0 ≤ w j)
    (Z : J → Finset I) (S O : Finset I) {q : ℝ} (hq : 0 ≤ q)
    {o m : I → ℝ} (ho : ∀ i, o i = if i ∈ O then 1 else 0)
    (hm : ∀ i, m i = if i ∈ S then
       ∑ j, w j * (f (insert i (Z j)) - f (Z j)) else 0) :
    q * (∑ j, w j * (f (Z j ∪ (O ∩ S)) - f (Z j))) ≤ q * ∑ i, m i * o i := by
  apply mul_le_mul_of_nonneg_left _ hq
  have h := sum_le_sum (s := univ) (fun j _ =>
    mul_le_mul_of_nonneg_left (singleton_gains hf (Z j) (O ∩ S)) (hw j))
  simp only [mul_sum] at h
  rw [sum_comm (s := univ) (t := O ∩ S)] at h
  apply h.trans
  have hi : O ∩ S = univ.filter (fun i => i ∈ O ∧ i ∈ S) := by
    ext i
    simp
  rw [hi, sum_filter]
  apply le_of_eq
  apply sum_congr rfl
  intro i _
  by_cases hO : i ∈ O <;> by_cases hS : i ∈ S <;> simp [hm, ho, hO, hS]

end Marginals
section LocalSearch
variable {f : Finset I → ℝ}

/-- Closing a whole color costs at least the sum of its individual
deletion losses, even when some of the losses are negative. -/
theorem deletion_gains (hf : Submodular f) (Z W : Finset I) :
    (∑ i ∈ W, (f Z - f (Z \ {i}))) ≤ f Z - f (Z \ W) := by
  have h := omitted_partial Z (fun i => ({i} : Finset I)) hf
    (fun _ _ hij => disjoint_singleton.mpr hij) W
  have hi : W.biUnion (fun i => ({i} : Finset I)) = W := by
    ext i
    simp
  rw [hi] at h
  exact h

/-- Both inequalities in (6.9), including elements not present in Z. -/
theorem local_losses (hf : Submodular f) (hn : ∀ U, 0 ≤ f U) (Z W S : Finset I) :
    (∑ i ∈ W, max (f Z - f (Z \ {i})) 0) ≤ f Z ∧
    (∑ i ∈ S, max (f Z - f (insert i Z)) 0) ≤ f Z := by
  constructor
  · let T := W.filter (fun i => 0 ≤ f Z - f (Z \ {i}))
    have h := (deletion_gains hf Z T).trans (sub_le_self _ (hn _))
    unfold T at h
    rw [sum_filter] at h
    simpa only [max_def', ite_eq_iff] using h
  · let T := S.filter (fun i => 0 ≤ f Z - f (insert i Z))
    have h : (∑ i ∈ T, (f Z - f (insert i Z))) ≤ f Z := by
      have hneg := singleton_gains hf Z T
      rw [sum_sub_distrib] at hneg ⊢
      linarith only [hneg, hn (Z ∪ T)]
    unfold T at h
    rw [sum_filter] at h
    simpa only [max_def', ite_eq_iff] using h

omit [DecidableEq I] in
/-- Numeric conversion of the summed exchange estimate (6.11) to (6.7).
A is the positive residual base weight, D the sparse pairing with x,
L the aggregate deletion loss, and T the dual-weighted slope. -/
theorem local_search {ν η n R K B V β ℓ A D L T : ℝ}
    (hν : 0 ≤ ν) (hsmall : 2 * ν ≤ 1) (hR : 1 ≤ R) (hK : 0 ≤ K)
    (hB : 0 ≤ B) (hBV : B ≤ V) (hℓ : 0 ≤ n * ℓ) (hstep : n * ℓ ≤ ν * B)
    (hβ : 10 * R * β * n^2 ≤ ν) (hscale : 100 * ν * R * (K + 1) ≤ η)
    (hbase : D ≤ A) (hloss : L ≤ R * K * V) (hslope : L ≤ T)
    (hexchange : (1 - ν) * A ≤ L + 2 * n * ℓ + 2 * ν * R * K * V +
       2 * ν * (R * K * V + n * ℓ) + 2 * R * β * n^2 * B) :
    D ≤ T + η * V / 4 := by
  have hv := hB.trans hBV
  have hR0 : 0 ≤ R := by linarith only [hR]
  have hrv := mul_nonneg (mul_nonneg hν hR0) hv
  have hrkv := mul_nonneg (mul_nonneg (mul_nonneg hν hR0) hK) hv
  have hB' : ν * B ≤ ν * R * V := by
    linarith only [mul_le_mul_of_nonneg_left hBV hν,
      mul_le_mul_of_nonneg_left hR (mul_nonneg hν hv)]
  have hx : (1 - ν) * A ≤ L + 8 * ν * R * (K + 1) * V := by
    linarith only [hexchange, hstep, mul_le_mul_of_nonneg_right hsmall hℓ,
      mul_le_mul_of_nonneg_right hβ hB, hB', hrv, hrkv]
  have he : A ≤ L + 18 * ν * R * (K + 1) * V := by
    apply le_of_mul_le_mul_left _ (show 0 < 1 - ν by linarith only [hsmall])
    have haux := mul_le_mul_of_nonneg_right hsmall (add_nonneg hrv hrkv)
    linarith only [hx, haux, mul_le_mul_of_nonneg_left hloss hν, hrv]
  linarith only [he, hbase, hslope, mul_le_mul_of_nonneg_right hscale hv, hrv, hrkv]

end LocalSearch
end Tight.Compare

#print axioms Tight.Compare.omitted_bands
#print axioms Tight.Compare.prefix_sandwich
#print axioms Tight.Compare.prefix_weighted

#print axioms Tight.Compare.Scheme.of_submodular
#print axioms Tight.Compare.top_estimates

#print axioms Tight.Compare.sparse_changes

#print axioms Tight.Compare.witness_deterministic

#print axioms Tight.Compare.witness_randomized
#print axioms Tight.Compare.sparse_singletons

#print axioms Tight.Compare.local_losses
#print axioms Tight.Compare.local_search
