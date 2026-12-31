import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Value queries in Algorithms 4 and 5

For a fixed finite scheme, G j counts the diagonal grid points in pass j.
The natural-number counts are for a single realized run. Pad probes skipped
by the pass or by early termination with zero. No averaging over tapes is
needed for the fifth-degree bound.
-/
noncomputable section
namespace Tight.Cost
open Finset MeasureTheory

variable {n p : ℕ} {G : Fin p → ℕ} {D η : ℝ}

def scale (n : ℕ) (D η : ℝ) : ℕ := ⌈4 * D * (n : ℝ)^2 / η⌉₊
def weight (G : Fin p → ℕ) : ℕ := ∑ j, (2 + 3 * G j)
def coefficient (D η : ℝ) (G : Fin p → ℕ) : ℝ :=
  2 + (4 * D / η + 1)^2 * weight G

structure Calls (n : ℕ) (G : Fin p → ℕ) where
  init : ℕ
  top : ℕ → Fin p → Fin n → ℕ
  grid : ℕ → (j : Fin p) → Fin (G j) → Fin n → ℕ
  candidate : ℕ → (j : Fin p) → Fin (G j) → ℕ
  init_le : init ≤ n + 1
  top_le : ∀ t j i, top t j i ≤ 2
  grid_le : ∀ t j k i, grid t j k i ≤ 2
  candidate_le : ∀ t j k, candidate t j k ≤ 1

namespace Calls
variable (c : Calls n G)

def passCost (t : ℕ) (j : Fin p) : ℕ :=
  (∑ i, c.top t j i) + ∑ k, ((∑ i, c.grid t j k i) + c.candidate t j k)

def total (D η : ℝ) : ℕ :=
  c.init + ∑ t ∈ range ((scale n D η)^2), ∑ j, c.passCost t j

private lemma probes (f : Fin n → ℕ) (h : ∀ i, f i ≤ 2) : ∑ i, f i ≤ 2*n := by
  simpa [mul_comm] using (sum_le_sum (s := univ) (fun i _ => h i))

theorem pass_bound (t : ℕ) (j : Fin p) :
    c.passCost t j ≤ 2*n + G j * (2*n + 1) := by
  refine Nat.add_le_add (probes _ (c.top_le t j)) ?_
  have h := sum_le_sum (s := univ) (fun k _ =>
    Nat.add_le_add (probes _ (c.grid_le t j k)) (c.candidate_le t j k))
  simpa using h

theorem count (D η : ℝ) (hn : 0 < n) :
    c.total D η ≤ n + 1 + (scale n D η)^2 * (weight G * n) := by
  have ht (t : ℕ) : ∑ j, c.passCost t j ≤ weight G * n := by
    unfold weight
    rw [sum_mul]
    exact sum_le_sum fun j _ => (c.pass_bound t j).trans (by
      nlinarith only [Nat.mul_le_mul_left (G j) hn])
  refine Nat.add_le_add c.init_le ?_
  simpa using sum_le_sum (s := range ((scale n D η)^2)) (fun t _ => ht t)

theorem value_queries (hn : 0 < n) (hD : 0 ≤ D) (hη : 0 < η) :
    (c.total D η : ℝ) ≤ coefficient D η G * (n : ℝ)^5 := by
  have h₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hs : (scale n D η : ℝ) ≤ (4 * D / η + 1) * n^2 := by
    refine (Nat.ceil_lt_add_one (show 0 ≤ 4 * D * (n : ℝ)^2 / η by positivity)).le.trans ?_
    rw [add_mul, one_mul, div_mul_eq_mul_div]
    exact add_le_add le_rfl (one_le_pow₀ h₁)
  have hb := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hs 2)
    (by positivity : 0 ≤ (weight G : ℝ) * n)
  have hi : (n : ℝ) + 1 ≤ 2 * (n : ℝ)^5 := by
    have h₅ : (n : ℝ) ≤ (n : ℝ)^5 := by
      simpa using pow_le_pow_right₀ h₁ (show 1 ≤ 5 by decide)
    linarith
  have h := Nat.cast_le (α := ℝ) |>.mpr (c.count D η hn)
  push_cast at h
  unfold coefficient
  linarith only [h,hi,hb]

end Calls

/-- Failure after h trials of any of at most R adaptive requests.
The events track the first k rejections of a given request. The contraction
hypothesis is the probability form of the conditional half-rejection bound. -/
theorem cap_failure {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {R h : ℕ} (bad : Fin R → ℕ → Set Ω)
    (step : ∀ i k, k < h → μ.real (bad i (k+1)) ≤ μ.real (bad i k) * (1/2))
    (budget : (R : ℝ) * (1/2)^h ≤ η) :
    μ.real (⋃ i, bad i h) ≤ η := by
  have each (i : Fin R) (k : ℕ) (hk : k ≤ h) : μ.real (bad i k) ≤ (1/2)^k := by
    induction k with
    | zero => simpa using measureReal_mono (μ := μ) (Set.subset_univ (bad i 0))
    | succ k ih =>
      rw [pow_succ]
      exact (step i k hk).trans (mul_le_mul_of_nonneg_right
        (ih (Nat.le_of_succ_le hk)) (by norm_num))
  refine (measureReal_iUnion_fintype_le _).trans ?_
  refine (sum_le_sum (s := univ) (fun i _ => each i h le_rfl)).trans ?_
  simpa using budget

end Tight.Cost
