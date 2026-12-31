import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Section 9.3, with the dense coordinates fixed.  P = ψ', Q = ψ''.
The derivative bounds are inputs. The calculation proves the second
derivative identity by the chain and product rules and then shows that
the stated padding dominates the potentially positive terms.
-/

namespace Tight.Curvature

noncomputable section

def U (a κ : ℝ) (ψ P G D : ℝ → ℝ) (b : ℝ) :=
  G (ψ b) + κ * ψ b + a * (P b * D (ψ b))

def Ub (a κ : ℝ) (ψ P Q G' D D' : ℝ → ℝ) (b : ℝ) :=
  G' (ψ b) * P b + κ * P b +
    a * (Q b * D (ψ b) + P b * (D' (ψ b) * P b))

theorem first (a κ : ℝ) (ψ P Q G G' D D' : ℝ → ℝ)
    (hψ : ∀ x, HasDerivAt ψ (P x) x)
    (hP : ∀ x, HasDerivAt P (Q x) x)
    (hG : ∀ x, HasDerivAt G (G' (ψ x)) (ψ x))
    (hD : ∀ x, HasDerivAt D (D' (ψ x)) (ψ x)) :
    deriv (U a κ ψ P G D) = Ub a κ ψ P Q G' D D' := by
  funext b
  have hg := ((hG b).comp b (hψ b)).add ((hψ b).const_mul κ)
  have hd := ((hP b).mul ((hD b).comp b (hψ b))).const_mul a
  exact (hg.add hd).deriv

/-- The second derivative with respect to b on page 33.
D'' = H'' - G'' is encoded in hD₂. -/
theorem second (a κ b : ℝ) (ψ P Q G G' D D' : ℝ → ℝ)
    {ψ₃ G₂ H₂ : ℝ}
    (hψ : ∀ x, HasDerivAt ψ (P x) x)
    (hP : ∀ x, HasDerivAt P (Q x) x)
    (hG : ∀ x, HasDerivAt G (G' (ψ x)) (ψ x))
    (hD : ∀ x, HasDerivAt D (D' (ψ x)) (ψ x))
    (hQ : HasDerivAt Q ψ₃ b)
    (hG₂ : HasDerivAt G' G₂ (ψ b))
    (hD₂ : HasDerivAt D' (H₂ - G₂) (ψ b)) :
    HasDerivAt (deriv (U a κ ψ P G D))
      (P b ^ 2 * ((1 - a * P b) * G₂ + a * P b * H₂)
       + Q b * (G' (ψ b) + κ) + 3 * a * P b * Q b * D' (ψ b)
       + a * ψ₃ * D (ψ b)) b := by
  rw [first a κ ψ P Q G G' D D' hψ hP hG hD]
  have hg := ((hG₂.comp b (hψ b)).mul (hP b)).add ((hP b).const_mul κ)
  have hd₁ := hQ.mul ((hD b).comp b (hψ b))
  have hd₂ := (hP b).mul ((hD₂.comp b (hψ b)).mul (hP b))
  apply (hg.add ((hd₁.add hd₂).const_mul a)).congr_deriv
  simp only [Function.comp_apply, Pi.mul_apply]
  ring

private theorem convex_nonpos {x y w : ℝ}
    (hx : x ≤ 0) (hy : y ≤ 0) (hw : 0 ≤ w) (hw' : w ≤ 1) :
    (1 - w) * x + w * y ≤ 0 :=
  add_nonpos (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hw') hx)
    (mul_nonpos_of_nonneg_of_nonpos hw hy)

/-- Mixed b,z entry after padding.  Here t = 1/B, Wz ≥ μ
and K μ ≥ C M₂. -/
theorem mixed_sign {a P Q Gbz Hbz Dz M₂ C t K Wz : ℝ}
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hp : 0 ≤ P) (hp' : P ≤ 1)
    (hg : Gbz ≤ 0) (hh : Hbz ≤ 0)
    (hq : |Q| ≤ M₂ * t) (hd : |Dz| ≤ C) (ht : 0 ≤ t)
    (hk : C * M₂ ≤ K * Wz) :
    P * ((1 - a * P) * Gbz + a * P * Hbz) + a * Q * Dz - K * Wz * t ≤ 0 := by
  have hv := convex_nonpos hg hh (mul_nonneg ha hp) (mul_le_one₀ ha' hp hp')
  have hbase := mul_nonpos_of_nonneg_of_nonpos hp hv
  have hcost : a * Q * Dz ≤ C * M₂ * t := by
    calc
      _ ≤ |a * Q * Dz| := le_abs_self _
      _ = a * (|Q| * |Dz|) := by rw [abs_mul, abs_mul, abs_of_nonneg ha, mul_assoc]
      _ ≤ 1 * (M₂ * t * C) := mul_le_mul ha'
        (mul_le_mul hq hd (abs_nonneg _) ((abs_nonneg _).trans hq))
        (mul_nonneg (abs_nonneg _) (abs_nonneg _)) zero_le_one
      _ = _ := by ring
  linarith only [hbase, hcost, mul_le_mul_of_nonneg_right hk ht]

/-- Pure b entry after padding.  t = 1/B and E = exp(-r/B).
On the transition K E ≥ C (3 M₂ + M₃). -/
theorem pure_sign {a P Q R Gbκ Gbb Hbb Db D M₂ M₃ C t K E : ℝ}
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hp : 0 ≤ P) (hp' : P ≤ 1)
    (hg : Gbb ≤ 0) (hh : Hbb ≤ 0) (hκ : 0 ≤ Gbκ) (hq0 : Q ≤ 0)
    (hq : |Q| ≤ M₂ * t) (hr : |R| ≤ M₃ * t ^ 2)
    (hdb : |Db| ≤ C * t) (hd : |D| ≤ C)
    (hk : C * (3 * M₂ + M₃) ≤ K * E) :
    P ^ 2 * ((1 - a * P) * Gbb + a * P * Hbb) + Q * Gbκ
      + 3 * a * P * Q * Db + a * R * D - K * E * t ^ 2 ≤ 0 := by
  have hw := mul_le_one₀ ha' hp hp'
  have hv := convex_nonpos hg hh (mul_nonneg ha hp) hw
  have hbase := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg P) hv
  have hκ' := mul_nonpos_of_nonpos_of_nonneg hq0 hκ
  have h1 : 3 * a * P * Q * Db ≤ 3 * C * M₂ * t ^ 2 := by
    calc
      _ ≤ |3 * a * P * Q * Db| := le_abs_self _
      _ = 3 * (a * P * (|Q| * |Db|)) := by
        simp only [abs_mul, abs_of_nonneg ha, abs_of_nonneg hp, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3)]
        ring
      _ ≤ 3 * (1 * (M₂ * t * (C * t))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hw (mul_le_mul hq hdb (abs_nonneg _) ((abs_nonneg _).trans hq))
            (mul_nonneg (abs_nonneg _) (abs_nonneg _)) zero_le_one) (by norm_num)
      _ = _ := by ring
  have h2 : a * R * D ≤ C * M₃ * t ^ 2 := by
    calc
      _ ≤ |a * R * D| := le_abs_self _
      _ = a * (|R| * |D|) := by rw [abs_mul, abs_mul, abs_of_nonneg ha, mul_assoc]
      _ ≤ 1 * (M₃ * t ^ 2 * C) := mul_le_mul ha'
        (mul_le_mul hr hd (abs_nonneg _) ((abs_nonneg _).trans hr))
        (mul_nonneg (abs_nonneg _) (abs_nonneg _)) zero_le_one
      _ = _ := by ring
  linarith only [hbase, hκ', h1, h2, mul_le_mul_of_nonneg_right hk (sq_nonneg t)]

/-- Entrywise input for the first padding step. Already signed entries
include those involving a and entries outside the transition. On the
transition, mixed and pure entries can be supplied before cancellation. -/
inductive FirstPad : ℝ → Prop where
  | signed {x : ℝ} (hx : x ≤ 0) : FirstPad x
  | dense {x y w : ℝ} (hx : x ≤ 0) (hy : y ≤ 0) (hw : 0 ≤ w) (hw' : w ≤ 1) :
      FirstPad ((1-w)*x+w*y)
  | mixed {a P Q Gbz Hbz Dz M₂ C t K Wz : ℝ}
      (ha : 0 ≤ a) (ha' : a ≤ 1) (hp : 0 ≤ P) (hp' : P ≤ 1)
      (hg : Gbz ≤ 0) (hh : Hbz ≤ 0)
      (hq : |Q| ≤ M₂ * t) (hd : |Dz| ≤ C) (ht : 0 ≤ t)
      (hk : C * M₂ ≤ K * Wz) :
      FirstPad (P * ((1 - a * P) * Gbz + a * P * Hbz) + a * Q * Dz - K * Wz * t)
  | pure {a P Q R Gbκ Gbb Hbb Db D M₂ M₃ C t K E : ℝ}
      (ha : 0 ≤ a) (ha' : a ≤ 1) (hp : 0 ≤ P) (hp' : P ≤ 1)
      (hg : Gbb ≤ 0) (hh : Hbb ≤ 0) (hκ : 0 ≤ Gbκ) (hq0 : Q ≤ 0)
      (hq : |Q| ≤ M₂ * t) (hr : |R| ≤ M₃ * t ^ 2)
      (hdb : |Db| ≤ C * t) (hd : |D| ≤ C)
      (hk : C * (3 * M₂ + M₃) ≤ K * E) :
      FirstPad (P ^ 2 * ((1 - a * P) * Gbb + a * P * Hbb) + Q * Gbκ
        + 3 * a * P * Q * Db + a * R * D - K * E * t ^ 2)

theorem FirstPad.nonpos {x : ℝ} (h : FirstPad x) : x ≤ 0 := by
  cases h with
  | signed hx => exact hx
  | dense hx hy hw hw' => exact convex_nonpos hx hy hw hw'
  | mixed ha ha' hp hp' hg hh hq hd ht hk =>
    exact mixed_sign ha ha' hp hp' hg hh hq hd ht hk
  | pure ha ha' hp hp' hg hh hκ hq0 hq hr hdb hd hk =>
    exact pure_sign ha ha' hp hp' hg hh hκ hq0 hq hr hdb hd hk

end
end Tight.Curvature
