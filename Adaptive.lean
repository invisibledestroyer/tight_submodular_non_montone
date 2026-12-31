import Transcript
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Ring

/-!
# Adaptive oracle transfer for Lemma 3

The oracle can be queried on any member of Q. Its value is real. Randomness
comes from an arbitrary probability space of tapes and is independent of the
finite uniform secret. The same state machine and initial state are used for
all oracles when a tape is fixed. A terminating path contains the output as
its final test, so the reference cost is one less than its length.
-/

namespace Tight.Adaptive

open MeasureTheory MatroidReview.Transcript

variable {Q A M S : Type}

/-- The state and oracle determine the whole terminating transcript. -/
theorem path_unique {step : M → Option (Sum Q (Q × (A → M)))} {f : Q → A} {m : M}
    {xs ys : List Q} {x y : Q × A}
    (p : Path step f m xs x) (p' : Path step f m ys y) : xs = ys ∧ x = y := by
  induction p generalizing ys y with
  | done h =>
    cases p' with
    | done h' =>
      rw [h] at h'
      cases h'
      exact ⟨rfl, rfl⟩
    | ask h' _ => rw [h] at h'; cases h'
  | ask h _ ih =>
    cases p' with
    | done h' => rw [h] at h'; cases h'
    | ask h' rest' =>
      rw [h] at h'
      cases h'
      obtain ⟨rfl, rfl⟩ := ih rest'
      exact ⟨rfl, rfl⟩

/-- In particular, the last answer is the oracle value at the output. -/
theorem path_output {step : M → Option (Sum Q (Q × (A → M)))} {f : Q → A} {m : M}
    {xs : List Q} {x : Q × A} (p : Path step f m xs x) : x.2 = f x.1 := by
  induction p with
  | done => rfl
  | ask _ _ ih => exact ih

variable [Fintype S]

/-- Secrets that disagree at any test of a given reference path. -/
noncomputable def failures (f : Q → ℝ) (g : S → Q → ℝ) (xs : List Q) : Finset S := by
  classical
  exact Finset.univ.filter (fun s => ∃ q ∈ xs, g s q ≠ f q)

/-- A union bound over the public path, with repeated queries allowed. -/
theorem failures_card_le (f : Q → ℝ) (g : S → Q → ℝ) (xs : List Q) {δ : ℝ}
    (hfixed : ∀ q, ((Finset.univ.filter (fun s => g s q ≠ f q)).card : ℝ)
      ≤ (Fintype.card S : ℝ) * δ) :
    ((failures f g xs).card : ℝ) ≤ (Fintype.card S : ℝ) * xs.length * δ := by
  classical
  induction xs with
  | nil => simp [failures]
  | cons q xs ih =>
    let first := Finset.univ.filter (fun s => g s q ≠ f q)
    have heq : failures f g (q :: xs) = first ∪ failures f g xs := by
      ext s
      simp [failures, first]
    rw [heq]
    calc
      _ ≤ (first.card : ℝ) + (failures f g xs).card := by
        exact_mod_cast Finset.card_union_le first (failures f g xs)
      _ ≤ (Fintype.card S : ℝ) * δ + (Fintype.card S : ℝ) * xs.length * δ :=
        add_le_add (hfixed q) ih
      _ = _ := by rw [List.length_cons, Nat.cast_add, Nat.cast_one]; ring

/-- Fix the tape. All secrets outside the union of disagreements replay
the same reference transcript, including the possibly unqueried output. -/
theorem fixed_path_sum (step : M → Option (Sum Q (Q × (ℝ → M)))) (start : M)
    (f : Q → ℝ) (g : S → Q → ℝ) (feasible : Q → Prop) (value : S → ℝ)
    {U diag δ : ℝ} (hdiag : 0 ≤ diag) (hU : 0 ≤ U)
    (hfixed : ∀ q, ((Finset.univ.filter (fun s => g s q ≠ f q)).card : ℝ)
      ≤ (Fintype.card S : ℝ) * δ)
    {xs : List Q} {x : Q × ℝ} (href : Path step f start xs x) (hfeas : feasible x.1)
    (hsecret : ∀ s, ∃ ys y, Path step (g s) start ys y ∧ value s = y.2)
    (hpublic : ∀ q, feasible q → f q ≤ diag) (hbound : ∀ s q, g s q ≤ U) :
    ∑ s, value s ≤ (Fintype.card S : ℝ) * (diag + xs.length * δ * U) := by
  classical
  let bad := failures f g xs
  have hpt (s : S) : value s ≤ diag + (if s ∈ bad then U else 0) := by
    obtain ⟨ys, y, ps, hv⟩ := hsecret s
    by_cases hs : s ∈ bad
    · rw [if_pos hs, hv, path_output ps]
      exact (hbound s y.1).trans (le_add_of_nonneg_left hdiag)
    · have hagree : ∀ q ∈ xs, g s q = f q := by
        intro q hq
        by_contra hne
        apply hs
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, q, hq, hne⟩
      have hxy := (path_unique (replay_path href hagree) ps).2
      rw [if_neg hs, add_zero, hv, ← hxy, path_output href]
      exact hpublic _ hfeas
  calc
    _ ≤ ∑ s, (diag + (if s ∈ bad then U else 0)) :=
      Finset.sum_le_sum (fun s _ => hpt s)
    _ = (Fintype.card S : ℝ) * diag + (bad.card : ℝ) * U := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter]
      have heq : Finset.univ.filter (fun s => s ∈ bad) = bad := by ext; simp
      rw [heq]
      simp [nsmul_eq_mul]
    _ ≤ (Fintype.card S : ℝ) * diag + (Fintype.card S : ℝ) * xs.length * δ * U :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right (failures_card_le f g xs hfixed) hU)
    _ = _ := by ring

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Integrating the fixed-tape inequality keeps the expected reference cost.
The reference budget may overestimate the actual number of queries. Only the
cost and the output values need to be integrable. The choice of paths need
not be measurable, and each oracle can have its own null set of bad tapes. -/
theorem randomized_sum (step : Ω → M → Option (Sum Q (Q × (ℝ → M)))) (start : Ω → M)
    (f : Q → ℝ) (g : S → Q → ℝ) (feasible : Q → Prop)
    (cost : Ω → ℝ) (value : S → Ω → ℝ)
    {U diag δ : ℝ} (hδ : 0 ≤ δ) (hdiag : 0 ≤ diag) (hU : 0 ≤ U)
    (hfixed : ∀ q, ((Finset.univ.filter (fun s => g s q ≠ f q)).card : ℝ)
      ≤ (Fintype.card S : ℝ) * δ)
    (href : ∀ᵐ ω ∂μ, ∃ qs out, Path (step ω) f (start ω) qs out ∧
      feasible out.1 ∧ (qs.length : ℝ) ≤ cost ω + 1)
    (hsecret : ∀ s, ∀ᵐ ω ∂μ, ∃ qs out, Path (step ω) (g s) (start ω) qs out ∧
      value s ω = out.2)
    (hpublic : ∀ q, feasible q → f q ≤ diag) (hbound : ∀ s q, g s q ≤ U)
    (hcost : Integrable cost μ) (hvalue : ∀ s, Integrable (value s) μ) :
    (∑ s, ∫ ω, value s ω ∂μ) ≤
      (Fintype.card S : ℝ) * (diag + ((∫ ω, cost ω ∂μ) + 1) * δ * U) := by
  have hall : ∀ᵐ ω ∂μ, ∀ s, ∃ qs out, Path (step ω) (g s) (start ω) qs out ∧
      value s ω = out.2 := ae_all_iff.mpr hsecret
  have hone : Integrable (fun _ : Ω => (1 : ℝ)) μ := integrable_const _
  have hterm : Integrable (fun ω => (cost ω + 1) * δ * U) μ :=
    ((hcost.add hone).mul_const δ).mul_const U
  have hmain : ∀ᵐ ω ∂μ, ∑ s, value s ω ≤
      (Fintype.card S : ℝ) * (diag + (cost ω + 1) * δ * U) := by
    apply (href.and hall).mono
    rintro ω ⟨⟨xs, x, hp, hf, hx⟩, hs⟩
    apply (fixed_path_sum (step ω) (start ω) f g feasible (fun s => value s ω)
      hdiag hU hfixed hp hf hs hpublic hbound).trans
    exact mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hx hδ) hU))
      (Nat.cast_nonneg _)
  calc
    _ = ∫ ω, ∑ s, value s ω ∂μ :=
      (integral_finset_sum Finset.univ (f := value) (fun s _ => hvalue s)).symm
    _ ≤ ∫ ω, (Fintype.card S : ℝ) * (diag + (cost ω + 1) * δ * U) ∂μ :=
      integral_mono_ae (integrable_finset_sum Finset.univ (f := value) (fun s _ => hvalue s))
        (((integrable_const diag).add hterm).const_mul _) hmain
    _ = _ := by
      rw [integral_const_mul, integral_add (integrable_const diag) hterm,
        integral_mul_const, integral_mul_const, integral_add hcost hone]
      simp

/-- The uniform-secret bound for an arbitrary randomized adaptive algorithm.
If the expected value for every secret is at least c times a common witness
bound W, a fixed-query disagreement rate δ can improve the public diagonal
bound by at most (expected number of public queries + 1) times δ times U. -/
theorem randomized_transfer [Nonempty S]
    (step : Ω → M → Option (Sum Q (Q × (ℝ → M)))) (start : Ω → M)
    (f : Q → ℝ) (g : S → Q → ℝ) (feasible : Q → Prop)
    (cost : Ω → ℝ) (value : S → Ω → ℝ)
    {c W U diag δ : ℝ} (hδ : 0 ≤ δ) (hdiag : 0 ≤ diag) (hU : 0 ≤ U)
    (hfixed : ∀ q, ((Finset.univ.filter (fun s => g s q ≠ f q)).card : ℝ)
      ≤ (Fintype.card S : ℝ) * δ)
    (href : ∀ᵐ ω ∂μ, ∃ qs out, Path (step ω) f (start ω) qs out ∧
      feasible out.1 ∧ (qs.length : ℝ) = cost ω + 1)
    (hsecret : ∀ s, ∀ᵐ ω ∂μ, ∃ qs out, Path (step ω) (g s) (start ω) qs out ∧
      value s ω = out.2)
    (hpublic : ∀ q, feasible q → f q ≤ diag) (hbound : ∀ s q, g s q ≤ U)
    (hcost : Integrable cost μ) (hvalue : ∀ s, Integrable (value s) μ)
    (hguarantee : ∀ s, c * W ≤ ∫ ω, value s ω ∂μ) :
    c * W ≤ diag + ((∫ ω, cost ω ∂μ) + 1) * δ * U := by
  have hN : 0 < (Fintype.card S : ℝ) := by exact_mod_cast Fintype.card_pos
  apply le_of_mul_le_mul_left _ hN
  calc
    _ = ∑ _s : S, c * W := by simp [nsmul_eq_mul]
    _ ≤ ∑ s, ∫ ω, value s ω ∂μ := Finset.sum_le_sum (fun s _ => hguarantee s)
    _ ≤ _ := by
      apply randomized_sum step start f g feasible cost value hδ hdiag hU hfixed _
        hsecret hpublic hbound hcost hvalue
      apply href.mono
      rintro ω ⟨xs, x, hp, hf, hx⟩
      exact ⟨xs, x, hp, hf, hx.le⟩

end Tight.Adaptive
