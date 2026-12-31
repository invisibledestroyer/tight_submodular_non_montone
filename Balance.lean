import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring

/-!
# Exact transverse balance, including (9.6)

Each index selects a dense pair (u,v) or a sparse pair (a,b).
Using only dense pairs covers Lemma 3. Designating one sparse index gives (9.6), with
its coordinate w equal to r = a+b. The functions are on ambient real
coordinates, so transverse derivatives at faces use a local extension.
No smoothness of the defect field is needed to establish exact balance.
-/

namespace Tight.Balance
variable {ι : Type*} [DecidableEq ι]

abbrev Point (ι : Type*) := ι → ℝ × ℝ
abbrev Params (ι : Type*) := ι → ℝ
variable (sparse : ι → Bool) (q : Params ι)

/-- The parameters preserved by a transverse displacement. -/
def project (x : Point ι) : Params ι := fun j =>
  if sparse j then (x j).1 + (x j).2
  else q j * (x j).1 + (1 - q j) * (x j).2

def diagonal (w : Params ι) : Point ι := fun j =>
  if sparse j then (q j * w j, (1 - q j) * w j) else (w j, w j)

def coefficient (x : Point ι) (j : ι) : ℝ :=
  if sparse j then (x j).1 - q j * ((x j).1 + (x j).2)
  else (x j).1 - (x j).2

/-- The i-th transverse line based at the diagonal.
Its direction is (1,-1) for sparse and (1-qᵢ,-qᵢ) for dense. -/
def line (w : Params ι) (i : ι) (t : ℝ) : Point ι := fun j =>
  let d := if j = i then t else 0
  if sparse j then (q j * w j + d, (1 - q j) * w j - d)
  else (w j + (1 - q j) * d, w j - q j * d)

theorem line_zero (w : Params ι) (i : ι) :
    line sparse q w i 0 = diagonal sparse q w := by
  funext j
  simp [line, diagonal]

theorem project_line (w : Params ι) (i : ι) (t : ℝ) :
    project sparse q (line sparse q w i t) = w := by
  funext j
  cases h : sparse j <;> simp only [project, line, h, Bool.false_eq_true, ↓reduceIte]
  all_goals ring

theorem coefficient_line (w : Params ι) (i j : ι) (t : ℝ) :
    coefficient sparse q (line sparse q w i t) j = if j = i then t else 0 := by
  cases h : sparse j <;> simp only [coefficient, line, h, Bool.false_eq_true, ↓reduceIte]
  all_goals ring

noncomputable def defect (F : Point ι → ℝ) (w : Params ι) (i : ι) : ℝ :=
  deriv (fun t => F (line sparse q w i t)) 0

variable [Fintype ι]

/-- Subtract all transverse defects at the projected point. -/
noncomputable def corrected (F : Point ι → ℝ) (x : Point ι) : ℝ :=
  F x - ∑ j, coefficient sparse q x j * defect sparse q F (project sparse q x) j

variable (F : Point ι → ℝ) (w : Params ι)

theorem preserve_diagonal :
    corrected sparse q F (diagonal sparse q w) = F (diagonal sparse q w) := by
  have hz (j : ι) : coefficient sparse q (diagonal sparse q w) j = 0 := by
    cases h : sparse j <;> simp [coefficient, diagonal, h]
    ring
  simp [corrected, hz]

theorem corrected_line (i : ι) (t : ℝ) :
    corrected sparse q F (line sparse q w i t) =
      F (line sparse q w i t) - t * defect sparse q F w i := by
  simp [corrected, project_line, coefficient_line, ite_mul]

/-- The first derivative in the chosen transverse direction is zero.
The only differentiability assumption is along that line at zero. -/
theorem exact_balance (i : ι)
    (hd : DifferentiableAt ℝ (fun t => F (line sparse q w i t)) 0) :
    HasDerivAt (fun t => corrected sparse q F (line sparse q w i t)) 0 0 := by
  simp_rw [corrected_line]
  have h₁ : HasDerivAt (fun t => F (line sparse q w i t)) (defect sparse q F w i) 0 :=
    hd.hasDerivAt
  have h₂ := (hasDerivAt_id' (0 : ℝ)).mul_const (defect sparse q F w i)
  simpa using h₁.sub h₂

/-- Adding a function of the projected parameters, as in (9.5) and (9.9),
preserves the exact derivative identity. -/
theorem balance_with_padding (P : Params ι → ℝ) (i : ι)
    (hd : DifferentiableAt ℝ (fun t => F (line sparse q w i t)) 0) :
    HasDerivAt (fun t => corrected sparse q F (line sparse q w i t)
                 + P (project sparse q (line sparse q w i t))) 0 0 := by
  simp_rw [project_line]
  exact (exact_balance sparse q F w i hd).add_const (P w)

end Tight.Balance

