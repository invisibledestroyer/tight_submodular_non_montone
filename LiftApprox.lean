import LiftScale
import LiftDensity
import LiftJets

/-! 有理多项式的同时偏导逼近与原 scores 的光滑提升。 -/
noncomputable section
namespace Tight.Repair
open Certificate Set
open scoped ContDiff
variable {I : Type} [Fintype I] [DecidableEq I]
variable {f : E I → ℝ} {ε : ℝ}

/-- Lower the required derivative count in one coordinate. -/
def lowerCount (m : A I → ℕ) (i j : A I) : ℕ := if j = i then m j - 1 else m j

lemma lower_sum (m : A I → ℕ) (i : A I) (hi : 0 < m i) :
    ∑ j, lowerCount m i j < ∑ j, m j := by
  apply Finset.sum_lt_sum
  · intro j _
    unfold lowerCount; split <;> omega
  · exact ⟨i, Finset.mem_univ _, by simp [lowerCount]; omega⟩

/-- Approximate all ordered partials whose per-coordinate counts are bounded by m.
The induction prescribes the normal derivative and the trace on a coordinate face. -/
theorem mixed_poly (m : A I → ℕ) (hf : Smooth f) (he : 0 < ε) :
    ∃ P : E I → ℝ, RatPoly P ∧ ∀ l : List (A I), (∀ i, l.count i ≤ m i) →
      ∀ x ∈ cube I, |jet l P x - jet l f x| ≤ ε := by
  induction hn : ∑ j, m j using Nat.strong_induction_on generalizing m f ε with
  | h n ih =>
    by_cases h : ∃ i, 0 < m i
    · obtain ⟨i,hi⟩ := h
      have hlt := (lower_sum m i hi).trans_eq hn
      have hh := half_pos he
      obtain ⟨Q,hQ,hQ'⟩ := ih _ hlt (lowerCount m i) (smD hf (axis i)) hh rfl
      obtain ⟨S,hS,hS'⟩ := ih _ hlt (lowerCount m i) hf hh rfl
      obtain ⟨P,hP,hD,hZ⟩ := prescribe i hQ hS
      have hs := poly_smooth hP
      refine ⟨P,hP,?_⟩
      intro l hl x hx
      by_cases hi' : i ∈ l
      · have hcount (j) : (l.erase i).count j ≤ lowerCount m i j := by
          by_cases e : j = i
          · subst j
            simpa [lowerCount] using Nat.sub_le_sub_right (hl i) 1
          · simpa [lowerCount,e] using hl j
        rw [jet_erase hs hi',jet_erase hf hi',hD]
        exact (hQ' _ hcount x hx).trans (half_le_self he.le)
      · have hcount (j) : l.count j ≤ lowerCount m i j := by
          by_cases e : j = i
          · subst j
            rw [List.count_eq_zero_of_not_mem hi']; exact Nat.zero_le _
          · simpa [lowerCount,e] using hl j
        apply le_trans _ (le_of_eq (add_halves ε))
        apply propagate (smJet hs l) (smJet hf l) i hh _ hx
        · rw [jet_agree hs (poly_smooth hS) hi' hZ]
          exact hS' _ hcount _ (face_mem i hx)
        · intro y hy
          rw [djet hs,djet hf,hD]
          exact hQ' _ hcount y hy
    · push Not at h
      obtain ⟨P,hP,hP'⟩ := uniform_poly hf.continuous he
      refine ⟨P,hP,?_⟩
      intro l hl
      cases l with
      | nil => exact hP'
      | cons i l =>
        have h0 := (hl i).trans (h i)
        simp at h0

lemma bound_of_jets {P : E I → ℝ} (hP : Smooth P) (hf : Smooth f) (n : ℕ)
    (h : ∀ l : List (A I), l.length ≤ n → ∀ x ∈ cube I, |jet l P x - jet l f x| ≤ ε) :
    Bound n ε (fun x => P x - f x) := by
  induction n generalizing P f with
  | zero => exact h [] le_rfl
  | succ n ih =>
    refine ⟨h [] (Nat.zero_le _),?_⟩
    intro i
    rw [dsub hP hf]
    apply ih (smD hP _) (smD hf _)
    intro l hl
    exact h (i::l) (Nat.succ_le_succ hl)

theorem smooth_density (n : ℕ) (hf : Smooth f) (he : 0 < ε) :
    ∃ P : E I → ℝ, RatPoly P ∧ Bound n ε (fun x => P x - f x) := by
  obtain ⟨P,hP,h⟩ := mixed_poly (fun _ => n) hf he
  exact ⟨P,hP,bound_of_jets (poly_smooth hP) hf n
    (fun l hl => h l (fun i => List.count_le_length.trans hl))⟩

#print axioms smooth_density
end Tight.Repair

namespace Tight.Lift
open Repair Certificate

theorem approx_scores : Approx Certificate.scores := by
  intro d p F hp hf hn hd hb _ ε he
  obtain ⟨a,ha,h⟩ := score_margin (q := p) hp (smooth_pull p hf)
    (fun x hx => hn _ (scale_mem hp hx)) (dr_pull hp hf hd) (bal_pull hp hf hb) he
  obtain ⟨P,hP,hclose⟩ := smooth_density 3 (smooth_pull p hf) ha
  obtain ⟨M,U,hr,hU,w,hw,hM⟩ := h P hP hclose
  unfold pull at hU hM
  rw [scale_witness] at hU
  rw [scale_diag hp] at hM
  exact ⟨M,U,hr,hU,param p w,feasible_param hp hw,hM⟩

#print axioms approx_scores
end Tight.Lift
