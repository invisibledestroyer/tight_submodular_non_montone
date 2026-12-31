import DenseArmPrefix

/-! A single affine minorant is exact on every upper level set of a
score vector. Ties need no choice of perturbation. Its total variation
is bounded in terms of the range of the payoff alone. -/
namespace Tight.Fair
open Finset Tight.Compare
variable {I : Type} [DecidableEq I] {f : Finset I → ℝ} {d x : I → ℝ}

lemma prefix_threshold {A : Finset I} {l : List I} (hg : PrefixGains f d A l)
    (hs : l.Pairwise (fun i j => x j ≤ x i)) (t : ℝ) :
    f A + (∑ i ∈ l.toFinset.filter (fun i => t ≤ x i), d i) =
      f (A ∪ l.toFinset.filter (fun i => t ≤ x i)) := by
  induction l generalizing A with
  | nil => simp
  | cons i l ih =>
    obtain ⟨hi,hd,hg'⟩ := hg
    obtain ⟨hord,hs'⟩ := List.pairwise_cons.mp hs
    rw [List.toFinset_cons,filter_insert]
    split
    · have hj : i ∉ l.toFinset.filter (fun j => t ≤ x j) :=
        fun h => hi (mem_filter.mp h).1
      have hu (S : Finset I) : A ∪ insert i S = insert i A ∪ S := by
        ext j
        simp only [mem_union,mem_insert]
        tauto
      rw [sum_insert hj,hd,hu,← ih hg' hs']
      ring
    rename_i hne
    have he : l.toFinset.filter (fun j => t ≤ x j) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro j hj
      obtain ⟨hj,ht⟩ := mem_filter.mp hj
      exact hne (ht.trans (hord j (List.mem_toFinset.mp hj)))
    simp [he]

variable [Fintype I] {M : ℝ}

lemma prefix_variation (h : ∀ S, f ∅ + ∑ i ∈ S, d i ≤ f S)
    (he : f ∅ + ∑ i, d i = f univ) (hb : ∀ S, f S ≤ M) :
    ∑ i, |d i| ≤ 2*M - f ∅ - f univ := by
  have ha (i : I) : |d i| = 2 * (if 0 ≤ d i then d i else 0) - d i := by
    split
    · rename_i hi
      rw [abs_of_nonneg hi]
      ring
    rename_i hi
    rw [abs_of_neg (lt_of_not_ge hi)]
    ring
  simp only [ha,sum_sub_distrib,← mul_sum,← sum_filter]
  have hp := (h (univ.filter fun i => 0 ≤ d i)).trans (hb _)
  linarith only [hp,he]

theorem prefix_minorant (x : I → ℝ) (hf : Submodular f)
    (hn : ∀ S, 0 ≤ f S) (hb : ∀ S, f S ≤ M) :
    ∃ d : I → ℝ, (∀ S, f ∅ + ∑ i ∈ S, d i ≤ f S) ∧
      (∀ t : ℝ, f ∅ + ∑ i ∈ univ.filter (fun i => t ≤ x i), d i =
        f (univ.filter (fun i => t ≤ x i))) ∧
      ∑ i, |d i| ≤ 2*M := by
  let le := fun i j => decide (x j ≤ x i)
  let l := (univ : Finset I).toList.mergeSort le
  have htr (i j k : I) (h : le i j = true) (h' : le j k = true) : le i k = true := by
    simp only [le,decide_eq_true_eq] at *
    exact h'.trans h
  have htot (i j : I) : (le i j || le j i) = true := by
    simpa [le] using le_total (x j) (x i)
  have hsort : l.Pairwise (fun i j => x j ≤ x i) := by
    simpa [l,le] using List.pairwise_mergeSort (le := le) htr htot (univ : Finset I).toList
  have hnd : l.Nodup := (List.mergeSort_perm _ _).nodup_iff.mpr (nodup_toList _)
  have hl : l.toFinset = univ := by ext; simp [l]
  let d := DenseArm.price f ∅ l
  have hg : PrefixGains f d ∅ l := DenseArm.prefix_price _ _ hnd
  have hm (S : Finset I) : f ∅ + ∑ i ∈ S, d i ≤ f S := by
    have h := prefix_upper hf hg S (by rw [hl]; exact subset_univ _)
    rw [empty_union] at h
    linarith only [h]
  refine ⟨d,hm,?_,?_⟩
  · intro t
    simpa only [hl,empty_union] using prefix_threshold hg hsort t
  have he := prefix_total hg
  rw [hl,empty_union] at he
  exact (prefix_variation hm (by linarith only [he]) hb).trans
    (by linarith only [hn ∅,hn univ])

end Tight.Fair
#print axioms Tight.Fair.prefix_threshold
#print axioms Tight.Fair.prefix_variation
#print axioms Tight.Fair.prefix_minorant
