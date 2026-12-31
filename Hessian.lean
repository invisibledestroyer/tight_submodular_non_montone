import Submodular
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# From Hessian signs to diminishing returns, including a smooth cutoff

All derivatives here are actual derivatives on real lines. The Hessian
condition is bilinear nonpositivity on pairs of nonnegative directions,
not negative semidefiniteness. For a finite matrix the condition follows
from entrywise nonpositivity by summation.
-/

namespace Tight.Hessian

open Set Tight.Submodular
noncomputable section

abbrev Pair (I : Type*) := (I → ℝ) × (I → ℝ)

variable {I : Type*}

/-- Derivatives are only required at points of the closed unit box.
The two lines in the second derivative may point in different directions. -/
structure Along (F : Pair I → ℝ) where
  first : Pair I → Pair I → ℝ
  second : Pair I → Pair I → Pair I → ℝ
  deriv : ∀ (x u : Pair I) (t : ℝ), x + t • u ∈ Icc (0 : Pair I) 1 →
    HasDerivAt (fun s : ℝ => F (x + s • u)) (first (x + t • u) u) t
  deriv_first : ∀ (x u v : Pair I) (t : ℝ), x + t • u ∈ Icc (0 : Pair I) 1 →
    HasDerivAt (fun s : ℝ => first (x + s • u) v) (second (x + t • u) u v) t

/-- The one-dimensional comparison used twice in the rectangle proof. -/
private theorem decreases {f d : ℝ → ℝ}
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f (d t) t)
    (hs : ∀ t ∈ Icc (0 : ℝ) 1, d t ≤ 0) : f 1 ≤ f 0 := by
  exact image_le_of_deriv_right_le_deriv_boundary
    (f := f) (f' := d) (a := 0) (b := 1) (B := fun _ => f 0) (B' := fun _ => 0)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    le_rfl continuousOn_const (fun t _ => (hasDerivAt_const t (f 0)).hasDerivWithinAt)
    (fun t ht => hs t (Ico_subset_Icc_self ht)) (right_mem_Icc.mpr zero_le_one)

private theorem scalar_box {x y h s t : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hh : 0 ≤ h)
    (hy : y + h ≤ 1) (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    0 ≤ x + t * h + s * (y - x) ∧ x + t * h + s * (y - x) ≤ 1 := by
  have hd := sub_nonneg.mpr hxy
  refine ⟨add_nonneg (add_nonneg hx (mul_nonneg ht.1 hh)) (mul_nonneg hs.1 hd), ?_⟩
  linarith only [hy, mul_le_mul_of_nonneg_right hs.2 hd, mul_le_mul_of_nonneg_right ht.2 hh]

private theorem rectangle {x y h : Pair I} (hx : 0 ≤ x) (hxy : x ≤ y) (hh : 0 ≤ h)
    (hy : y + h ≤ 1) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    x + t • h + s • (y - x) ∈ Icc (0 : Pair I) 1 := by
  have h₁ (i : I) := scalar_box (x := x.1 i) (y := y.1 i) (h := h.1 i)
    (hx.1 i) (hxy.1 i) (hh.1 i) (hy.1 i) hs ht
  have h₂ (i : I) := scalar_box (x := x.2 i) (y := y.2 i) (h := h.2 i)
    (hx.2 i) (hxy.2 i) (hh.2 i) (hy.2 i) hs ht
  exact ⟨⟨fun i => (h₁ i).1, fun i => (h₂ i).1⟩, ⟨fun i => (h₁ i).2, fun i => (h₂ i).2⟩⟩

/-- First compare the derivatives in the increment direction across the
two base points. Then compare the gains along the two parallel segments. -/
theorem dr_of_hessian (F : Pair I → ℝ) (dF : Along F)
    (h : ∀ x ∈ Icc (0 : Pair I) 1, ∀ u v : Pair I, 0 ≤ u → 0 ≤ v →
      dF.second x u v ≤ 0) : DR F := by
  intro x y v hx hxy hv hy
  have hu : 0 ≤ y - x :=
    ⟨fun i => sub_nonneg.mpr (hxy.1 i), fun i => sub_nonneg.mpr (hxy.2 i)⟩
  have hbox (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :=
    rectangle hx hxy hv hy hs ht
  have hend (t : ℝ) : x + t • v + (y - x) = y + t • v := by
    rw [add_right_comm, add_sub_cancel]
  have compare (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      dF.first (y + t • v) v - dF.first (x + t • v) v ≤ 0 := by
    have hd := decreases
      (f := fun s : ℝ => dF.first (x + t • v + s • (y - x)) v)
      (d := fun s : ℝ => dF.second (x + t • v + s • (y - x)) (y - x) v)
      (fun s hs => dF.deriv_first _ _ _ s (hbox t ht s hs))
      (fun s hs => h _ (hbox t ht s hs) _ _ hu hv)
    simp only [one_smul, hend, zero_smul, add_zero] at hd
    exact sub_nonpos.mpr hd
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt
      (fun s : ℝ => F (y + s • v) - F (x + s • v))
      (dF.first (y + t • v) v - dF.first (x + t • v) v) t := by
    intro t ht
    have hx' := hbox t ht 0 (left_mem_Icc.mpr zero_le_one)
    have hy' := hbox t ht 1 (right_mem_Icc.mpr zero_le_one)
    rw [zero_smul, add_zero] at hx'
    rw [one_smul, hend] at hy'
    exact (dF.deriv y v t hy').sub (dF.deriv x v t hx')
  have hfinal := decreases hd compare
  simp only [one_smul, zero_smul, add_zero] at hfinal
  linarith only [hfinal]

/-- A cutoff equal to zero near the paired diagonal uses the public
function J₀ there. At points where the cutoff is one it retains J. -/
def cutoff (J₀ J θ : Pair I → ℝ) (x : Pair I) : ℝ := J₀ x + θ x * (J x - J₀ x)

theorem cutoff_zero {J₀ J θ : Pair I → ℝ} {x : Pair I} (h : θ x = 0) :
    cutoff J₀ J θ x = J₀ x := by simp [cutoff, h]

theorem cutoff_one {J₀ J θ : Pair I → ℝ} {x : Pair I} (h : θ x = 1) :
    cutoff J₀ J θ x = J x := by simp [cutoff, h]

theorem cutoff_bounds {J₀ J θ : Pair I → ℝ} {x : Pair I} {U : ℝ}
    (h₀ : J₀ x ∈ Icc (0 : ℝ) U) (h : J x ∈ Icc (0 : ℝ) U)
    (hθ : θ x ∈ Icc (0 : ℝ) 1) : cutoff J₀ J θ x ∈ Icc (0 : ℝ) U := by
  have hc := sub_nonneg.mpr hθ.2
  unfold cutoff
  constructor
  · linarith only [mul_nonneg hc h₀.1, mul_nonneg hθ.1 h.1]
  · linarith only [mul_le_mul_of_nonneg_left h₀.2 hc, mul_le_mul_of_nonneg_left h.2 hθ.1]

/-- Both mixed first-derivative terms appear in the second product rule.
The derivative proofs below are obtained by differentiating the product. -/
def cutoffAlong {J₀ J θ : Pair I → ℝ} (d₀ : Along J₀) (d : Along J) (dθ : Along θ) :
    Along (cutoff J₀ J θ) where
  first x v := d₀.first x v + (dθ.first x v * (J x - J₀ x) +
    θ x * (d.first x v - d₀.first x v))
  second x u v := d₀.second x u v +
    ((dθ.second x u v * (J x - J₀ x) + dθ.first x v * (d.first x u - d₀.first x u)) +
      (dθ.first x u * (d.first x v - d₀.first x v) + θ x * (d.second x u v - d₀.second x u v)))
  deriv x u t ht :=
    (d₀.deriv x u t ht).add ((dθ.deriv x u t ht).mul
      ((d.deriv x u t ht).sub (d₀.deriv x u t ht)))
  deriv_first x u v t ht :=
    (d₀.deriv_first x u v t ht).add
      (((dθ.deriv_first x u v t ht).mul ((d.deriv x u t ht).sub (d₀.deriv x u t ht))).add
        ((dθ.deriv x u t ht).mul
          ((d.deriv_first x u v t ht).sub (d₀.deriv_first x u v t ht))))

/-- Use one index per arm of each pair. -/
def coord (x : Pair I) : I ⊕ I → ℝ := Sum.elim x.1 x.2

theorem coord_nonneg {u : Pair I} (hu : 0 ≤ u) (i : I ⊕ I) : 0 ≤ coord u i := by
  cases i with
  | inl i => exact hu.1 i
  | inr i => exact hu.2 i

variable [Fintype I]

/-- On nonnegative vectors this is the sum of all coordinates, i.e. the
one-norm. No choice of normed-space instance on the product is needed. -/
def mass (u : Pair I) : ℝ := ∑ i, coord u i

theorem mass_nonneg {u : Pair I} (hu : 0 ≤ u) : 0 ≤ mass u :=
  Finset.sum_nonneg (fun i _ => coord_nonneg hu i)

/-- Entrywise control implies the directional bound used for the cutoff. -/
theorem matrix_bound (H : I ⊕ I → I ⊕ I → ℝ) {a : ℝ}
    (h : ∀ i j, H i j ≤ -a) {u v : Pair I} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (∑ i, ∑ j, H i j * coord u i * coord v j) ≤ -a * mass u * mass v := by
  calc
    _ ≤ ∑ i, ∑ j, -a * coord u i * coord v j :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (h i j) (coord_nonneg hu i)) (coord_nonneg hv j)
    _ = _ := by simp only [mass, ← Finset.mul_sum, ← Finset.sum_mul]

/-- An entrywise nonpositive matrix representing the second directional
derivatives suffices for diminishing returns. -/
theorem dr_of_matrix (F : Pair I → ℝ) (dF : Along F) (H : Pair I → I ⊕ I → I ⊕ I → ℝ)
    (heq : ∀ x ∈ Icc (0 : Pair I) 1, ∀ u v : Pair I,
      dF.second x u v = ∑ i, ∑ j, H x i j * coord u i * coord v j)
    (hH : ∀ x ∈ Icc (0 : Pair I) 1, ∀ i j, H x i j ≤ 0) : DR F := by
  apply dr_of_hessian F dF
  intro x hx u v hu hv
  rw [heq x hx]
  simpa only [neg_zero, zero_mul] using
    matrix_bound (H x) (a := 0) (fun i j => by simpa using hH x hx i j) hu hv

/-- Analytic inputs of the cutoff argument. Here r is the distance to
the diagonal. The weighted derivative estimates also make sense at r = 0.
In the logarithmic cutoff construction A and B can be made small by
widening the interval in log distance. -/
structure CutoffBounds {J₀ J θ : Pair I → ℝ} (d₀ : Along J₀) (d : Along J) (dθ : Along θ)
    (r : Pair I → ℝ) (a K A B : ℝ) : Prop where
  hK : 0 ≤ K
  room : (2 * A + B) * K ≤ a
  range : ∀ x ∈ Icc (0 : Pair I) 1, θ x ∈ Icc (0 : ℝ) 1
  curv₀ : ∀ x ∈ Icc (0 : Pair I) 1, ∀ u v : Pair I, 0 ≤ u → 0 ≤ v →
    d₀.second x u v ≤ -a * mass u * mass v
  curv : ∀ x ∈ Icc (0 : Pair I) 1, ∀ u v : Pair I, 0 ≤ u → 0 ≤ v →
    d.second x u v ≤ -a * mass u * mass v
  gap : ∀ x ∈ Icc (0 : Pair I) 1, |J x - J₀ x| ≤ K * r x ^ 2
  firstGap : ∀ x ∈ Icc (0 : Pair I) 1, ∀ u : Pair I, 0 ≤ u →
    |d.first x u - d₀.first x u| ≤ K * mass u * r x
  firstCutoff : ∀ x ∈ Icc (0 : Pair I) 1, ∀ u : Pair I, 0 ≤ u →
    |dθ.first x u| * r x ≤ A * mass u
  secondCutoff : ∀ x ∈ Icc (0 : Pair I) 1, ∀ u v : Pair I, 0 ≤ u → 0 ≤ v →
    |dθ.second x u v| * r x ^ 2 ≤ B * mass u * mass v

/-- Cancel a distance factor without dividing by it. -/
private theorem weighted_product {x y r a b : ℝ} (hx : |x| * r ≤ a)
    (hy : |y| ≤ b * r) (hb : 0 ≤ b) : x * y ≤ a * b := by
  calc
    _ ≤ |x * y| := le_abs_self _
    _ = |x| * |y| := abs_mul _ _
    _ ≤ |x| * (b * r) := mul_le_mul_of_nonneg_left hy (abs_nonneg _)
    _ = |x| * r * b := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hx hb

/-- The original Hessian margin pays simultaneously for the two mixed
terms and the term involving the second derivative of the cutoff. -/
theorem cutoff_dr (J₀ J θ : Pair I → ℝ) (d₀ : Along J₀) (d : Along J) (dθ : Along θ)
    (r : Pair I → ℝ) (a K A B : ℝ) (h : CutoffBounds d₀ d dθ r a K A B) :
    DR (cutoff J₀ J θ) := by
  apply dr_of_hessian _ (cutoffAlong d₀ d dθ)
  intro x hx u v hu hv
  have h₀ := mul_le_mul_of_nonneg_left (h.curv₀ x hx u v hu hv)
    (sub_nonneg.mpr (h.range x hx).2)
  have h₁ := mul_le_mul_of_nonneg_left (h.curv x hx u v hu hv) (h.range x hx).1
  have h₂ := weighted_product (h.secondCutoff x hx u v hu hv) (h.gap x hx) h.hK
  have h₃ := weighted_product (h.firstCutoff x hx v hv) (h.firstGap x hx u hu)
    (mul_nonneg h.hK (mass_nonneg hu))
  have h₄ := weighted_product (h.firstCutoff x hx u hu) (h.firstGap x hx v hv)
    (mul_nonneg h.hK (mass_nonneg hv))
  have h₅ := mul_le_mul_of_nonneg_right h.room (mul_nonneg (mass_nonneg hu) (mass_nonneg hv))
  simp only [cutoffAlong]
  linarith only [h₀, h₁, h₂, h₃, h₄, h₅]

end
end Tight.Hessian
