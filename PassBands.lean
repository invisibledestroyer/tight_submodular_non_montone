import CertSearch
import Prefix

namespace Tight.FiniteLP
open Finset

variable {η : ℚ} {gs : List Mesh} {c : Cutoff} {t : ℝ}

def atCut (η : ℚ) : Cutoff → List Mesh → ℕ → Cutoff
  | c, _, 0 => c
  | c, [], _+1 => c
  | c, g :: gs, k+1 => atCut η (advance η c g) gs k

lemma cut_step (η : ℚ) (c : Cutoff) (gs : List Mesh) (j : Fin gs.length) :
    atCut η c gs (j.val+1) = advance η (atCut η c gs j.val) (gs.get j) := by
  induction gs generalizing c with
  | nil => exact Fin.elim0 j
  | cons g gs ih =>
    cases j using Fin.cases with
    | zero => simp [atCut]
    | succ j => exact ih (advance η c g) j

lemma good_at (h : Grid.Good scheme η t c gs) (j : Fin gs.length) :
    legal η (atCut η c gs j.val) (gs.get j) ∧ t ≤ ((gs.get j).alpha:ℝ) := by
  induction gs generalizing c with
  | nil => exact Fin.elim0 j
  | cons g gs ih =>
    cases j using Fin.cases with
    | zero => exact ⟨h.1,h.2.1⟩
    | succ j => exact ih h.2.2 j

lemma cut_drop (h : Grid.Good scheme η t c gs) {k : ℕ} (hk : k < gs.length) :
    (atCut η c gs (k+1) : ℚ) < (atCut η c gs k : ℚ) := by
  rw [cut_step η c gs ⟨k,hk⟩]
  exact advance_drop (good_at h ⟨k,hk⟩).1

lemma cut_decreases (h : Grid.Good scheme η t c gs) {j k : ℕ}
    (hj : j ≤ k) (hk : k ≤ gs.length) :
    (atCut η c gs k : ℚ) ≤ (atCut η c gs j : ℚ) := by
  induction k, hj using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    exact (cut_drop h hk).le.trans (ih (Nat.le_of_succ_le hk))

variable {I : Type} [Fintype I] [DecidableEq I]

def omitted (η : ℚ) (c : Cutoff) (gs : List Mesh) (x : I → ℚ)
    (j : Fin gs.length) : Finset I :=
  univ.filter fun i => (atCut η c gs (j.val+1):ℚ) < x i ∧ x i < (atCut η c gs j.val:ℚ)

omit [DecidableEq I] in
lemma bands_disjoint (h : Grid.Good scheme η t c gs) (x : I → ℚ)
    (j k : Fin gs.length) (hne : j ≠ k) :
    Disjoint (omitted η c gs x j) (omitted η c gs x k) := by
  rw [disjoint_left]
  intro i hi hi'
  obtain ⟨hu,hv⟩ := (mem_filter.mp hi).2
  obtain ⟨hw,hz⟩ := (mem_filter.mp hi').2
  rcases lt_or_gt_of_ne hne with hlt|hlt
  · exact (hu.trans hz).not_ge (cut_decreases h (show j.val+1 ≤ k.val from hlt) k.isLt.le)
  exact (hw.trans hv).not_ge (cut_decreases h (show k.val+1 ≤ j.val from hlt) j.isLt.le)

theorem omission_loss (h : Grid.Good scheme η t c gs) (x : I → ℚ)
    (O : Finset I) {f : Finset I → ℝ} (hf : Compare.Submodular f) (hn : ∀ U, 0 ≤ f U) :
    (∑ j, (f O - f (O \ omitted η c gs x j))) ≤ f O :=
  Compare.omitted_bands O _ hf hn (bands_disjoint h x)

end Tight.FiniteLP
#print axioms Tight.FiniteLP.omission_loss
