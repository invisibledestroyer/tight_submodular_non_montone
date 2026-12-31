import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finite dual accounting for §§3, 6 and 7.
The LP certificate is supplied as an equality of weighted row evaluations.
The section on passes takes the local analytic and search estimates as hypotheses. -/
namespace Tight.Compare
open Finset
set_option maxHeartbeats 800000

section Averaging

variable {ι : Type*} [Fintype ι]
  {η αStar V value pairing : ℝ} {α cmp reward price : ι → ℝ}

/-- Each pass uses its own candidate and pairing. The loss from all omitted
bands is charged once, even when an individual loss is negative. -/
theorem average_core {factor cost : ℝ}
    (hα : 0 ≤ αStar) (hV : 0 ≤ V) (hf : 0 ≤ factor)
    (hαj : ∀ j, αStar ≤ α j) (hcmp : ∀ j, 0 ≤ cmp j)
    (hN : 0 < (Fintype.card ι : ℝ)) (hηN : 1 ≤ η * Fintype.card ι)
    (hloss : ∑ j, (V - cmp j) ≤ V)
    (hreward : ∑ j, reward j ≤ (Fintype.card ι : ℝ) * value)
    (hprice : ∑ j, price j = (Fintype.card ι : ℝ) * pairing)
    (hpass : ∀ j, α j * factor * cmp j ≤ reward j + price j + cost) :
    αStar * factor * (1 - η) * V ≤ value + pairing + cost := by
  have hsum : (Fintype.card ι : ℝ) * ((1 - η) * V) ≤ ∑ j, cmp j := by
    rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul] at hloss
    linarith only [hloss, mul_le_mul_of_nonneg_right hηN hV]
  have ht := Finset.sum_le_sum (s := Finset.univ) (fun j _ =>
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hαj j) hf) (hcmp j)).trans (hpass j))
  rw [← Finset.mul_sum, sum_add_distrib, sum_add_distrib, sum_const, card_univ,
    nsmul_eq_mul] at ht
  apply le_of_mul_le_mul_left _ hN
  linarith only [ht, hreward, hprice,
    mul_le_mul_of_nonneg_left hsum (mul_nonneg hα hf)]

/-- Equation (6.13), allowing the best candidate to replace the mean. -/
theorem deterministic_average
    (hη : 0 ≤ η) (h4 : 4 * η ≤ 1) (hα : 0 ≤ αStar) (hα1 : αStar ≤ 1)
    (hV : 0 ≤ V) (hαj : ∀ j, αStar ≤ α j) (hcmp : ∀ j, 0 ≤ cmp j)
    (hN : 0 < (Fintype.card ι : ℝ)) (hηN : 1 ≤ η * Fintype.card ι)
    (hloss : ∑ j, (V - cmp j) ≤ V)
    (hreward : ∑ j, reward j ≤ (Fintype.card ι : ℝ) * value)
    (hprice : ∑ j, price j = (Fintype.card ι : ℝ) * pairing)
    (hpass : ∀ j, α j * (1 - 4 * η) * cmp j ≤ reward j + price j + η * V) :
    (αStar - 6 * η) * V ≤ value + pairing := by
  have H := average_core hα hV (sub_nonneg.mpr h4) hαj hcmp hN hηN
    hloss hreward hprice hpass
  linarith only [H, mul_nonneg (sub_nonneg.mpr hα1) (mul_nonneg hη hV),
    mul_nonneg (mul_nonneg hα hV) (mul_nonneg hη hη)]

/-- Equation (7.1) before taking the conditional expectation in the outer loop. -/
theorem randomized_average
    (hη : 0 ≤ η) (h4 : 4 * η ≤ 1) (hα : 0 ≤ αStar) (hα1 : αStar ≤ 1)
    (hV : 0 ≤ V) (hαj : ∀ j, αStar ≤ α j) (hcmp : ∀ j, 0 ≤ cmp j)
    (hN : 0 < (Fintype.card ι : ℝ)) (hηN : 1 ≤ η * Fintype.card ι)
    (hloss : ∑ j, (V - cmp j) ≤ V)
    (hreward : ∑ j, reward j ≤ (Fintype.card ι : ℝ) * value)
    (hprice : ∑ j, price j = (Fintype.card ι : ℝ) * pairing)
    (hpass : ∀ j, α j * (1 - η) * cmp j ≤ reward j + price j + η * V / 10) :
    (αStar - 3 * η) * V ≤ value + pairing := by
  have H := average_core hα hV (factor := 1 - η) (by linarith only [hη,h4])
    hαj hcmp hN hηN hloss hreward hprice hpass
  linarith only [H, mul_nonneg hη hV,
    mul_nonneg (sub_nonneg.mpr hα1) (mul_nonneg hη hV),
    mul_nonneg (mul_nonneg hα hV) (mul_nonneg hη hη)]

end Averaging

/-! ## The grid, the signed rows and the dual certificate -/

section Grid

variable {I X D N : Type*} [Fintype I] [Fintype X] [Fintype D] [Fintype N]

/-- A diagonal grid point is indexed by X. A dense row is indexed by
D (the class/point pair). N indexes the nonspecial homogeneous rows.
All the element functions are extended by zero outside their class:
g on its dense class, m and π on the sparse class. -/
structure Grid (I X D N : Type*) where
  x : I → ℝ
  o : I → ℝ
  p : D → ℝ
  g : D → I → ℝ
  m : X → I → ℝ
  π : I → ℝ
  sPlus : D → ℝ
  sMinus : D → ℝ
  sb : X → ℝ
  diff : X → ℝ
  top : ℝ
  ordinary : N → ℝ
  t : ℝ
  witness : ℝ

/-- Both signs of the balance equality have their own nonnegative
multipliers. All ordinary multipliers are retained in the certificate. -/
structure Dual (X D N : Type*) where
  pos : D → ℝ
  neg : D → ℝ
  sparse : X → ℝ
  last : ℝ
  normal : N → ℝ
  pos_nn : ∀ j, 0 ≤ pos j
  neg_nn : ∀ j, 0 ≤ neg j
  sparse_nn : ∀ j, 0 ≤ sparse j
  last_nn : 0 ≤ last
  normal_nn : ∀ j, 0 ≤ normal j

variable (a : Grid I X D N) (μ : Dual X D N)

/-- The coefficient bound B in (3.4). -/
noncomputable def budget : ℝ :=
  1 + (∑ n, μ.normal n) + (∑ j, (μ.pos j + μ.neg j)) + (∑ X, μ.sparse X) + μ.last

noncomputable def balance (j : D) : ℝ :=
  (1 - a.p j) * a.sPlus j - a.p j * a.sMinus j

noncomputable def special : ℝ :=
  (∑ j, (μ.pos j * balance a j + μ.neg j * (-balance a j))) +
  (∑ X, μ.sparse X * (a.sb X - a.diff X)) + μ.last * a.top

/-- Evaluation of the complete unnormalized homogeneous identity in §3.2. -/
def identityAt (α : ℝ) : Prop :=
  a.t - α * a.witness = (∑ n, μ.normal n * a.ordinary n) + special a μ

theorem dual_budget :
    (∑ n, μ.normal n) ≤ budget μ ∧ μ.last ≤ budget μ := by
  have hn := Finset.sum_nonneg (s := Finset.univ) (fun j _ => μ.normal_nn j)
  have hd := Finset.sum_nonneg (s := Finset.univ)
    (fun j _ => add_nonneg (μ.pos_nn j) (μ.neg_nn j))
  have hs := Finset.sum_nonneg (s := Finset.univ) (fun j _ => μ.sparse_nn j)
  unfold budget
  constructor <;> linarith only [hn, hd, hs, μ.last_nn]

omit [Fintype I] in
/-- Equation (3.4), also (3.3) when the per-row slack e is zero. -/
theorem dual_bound {α e : ℝ}
    (hid : identityAt a μ α) (he : 0 ≤ e) (hn : ∀ n, -e ≤ a.ordinary n) :
    α * a.witness ≤ a.t - special a μ + budget μ * e := by
  have hs := Finset.sum_le_sum (s := Finset.univ)
    (fun n _ => mul_le_mul_of_nonneg_left (hn n) (μ.normal_nn n))
  rw [← Finset.sum_mul] at hs
  unfold identityAt at hid
  linarith only [hid, hs, mul_le_mul_of_nonneg_right (dual_budget μ).1 he]

/-- Positive and negative arm slopes obtained after thinning the comparison set. -/
structure ArmSlopes : Prop where
  support : ∀ j i, a.g j i = 0 ∨ a.x i ≠ 0
  positive : ∀ j, a.sPlus j = ∑ i, a.o i * (a.p j / a.x i) * a.g j i
  negative : ∀ j, a.sMinus j = (∑ i, a.g j i) - a.sPlus j

omit [Fintype X] [Fintype D] [Fintype N] in
/-- Equation (6.6), also the dense equation in §7.2. -/
theorem dense_balance (ha : ArmSlopes a) (j : D) :
    balance a j = ∑ i, (a.p j / a.x i) * a.g j i * (a.o i - a.x i) := by
  unfold balance
  rw [ha.negative j, ha.positive j, mul_sub (a.p j), sub_sub_eq_add_sub,
    Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← sum_add_distrib, ← sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rcases ha.support j i with h | h
  · rw [h]
    ring
  · have heq := div_mul_cancel₀ (a.p j) h
    linarith only [congrArg (fun v : ℝ => v * a.g j i) heq]

/-- The coefficient on an element from all positive and negative versions
of the dense rows. The sign reversal comes from subtracting the dual sum. -/
noncomputable def densePrice (i : I) : ℝ :=
  ∑ j, (a.p j / a.x i) * (μ.neg j - μ.pos j) * a.g j i

noncomputable def sparsePrice (q : ℝ) (i : I) : ℝ :=
  q * ∑ X, μ.sparse X * a.m X i

noncomputable def direction (q : ℝ) (i : I) : ℝ :=
  densePrice a μ i + sparsePrice a μ q i - μ.last * a.π i

noncomputable def pairing (q : ℝ) : ℝ :=
  ∑ i, direction a μ q i * (a.o i - a.x i)

omit [Fintype X] [Fintype N] in
theorem dense_signed (ha : ArmSlopes a) :
    -(∑ j, (μ.pos j * balance a j + μ.neg j * (-balance a j))) =
      ∑ i, densePrice a μ i * (a.o i - a.x i) := by
  unfold densePrice
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [dense_balance a ha j, ← Finset.sum_neg_distrib, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

omit [Fintype D] [Fintype N] in
theorem sparse_price_sum (q : ℝ) (v : I → ℝ) :
    ∑ i, sparsePrice a μ q i * v i =
      ∑ X, μ.sparse X * (q * ∑ i, a.m X i * v i) := by
  unfold sparsePrice
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro X _
  apply Finset.sum_congr rfl
  intro i _
  ring

omit [Fintype D] [Fintype N] in
/-- The hypothesis on diff is the singleton bound (deterministic)
or the tangent bound (randomized). The second hypothesis is exactly the
weighted local search guarantee (6.7) with error δ. -/
theorem sparse_signed {q δ : ℝ}
    (hdiff : ∀ X, a.diff X ≤ q * ∑ i, a.m X i * a.o i)
    (hlocal : ∑ i, sparsePrice a μ q i * a.x i ≤ (∑ X, μ.sparse X * a.sb X) + δ) :
    -(∑ X, μ.sparse X * (a.sb X - a.diff X)) ≤
      (∑ i, sparsePrice a μ q i * (a.o i - a.x i)) + δ := by
  have hd := Finset.sum_le_sum (s := Finset.univ)
    (fun X _ => mul_le_mul_of_nonneg_left (hdiff X) (μ.sparse_nn X))
  rw [← sparse_price_sum a μ q a.o] at hd
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  linarith only [hd, hlocal]

omit [Fintype D] [Fintype N] in
/-- When using independent samples, exact sparse derivatives make the
weighted local-search comparison an equality. -/
theorem sparse_exact {ξ : ℝ}
    (hs : ∀ X, a.sb X = ξ * ∑ i, a.m X i * a.x i) :
    ∑ i, sparsePrice a μ ξ i * a.x i = ∑ X, μ.sparse X * a.sb X := by
  rw [sparse_price_sum a μ ξ a.x]
  simp_rw [hs]

omit [Fintype X] [Fintype D] [Fintype N] in
theorem top_signed {err : ℝ}
    (htop : (∑ i, a.π i * a.o i) ≤ a.top)
    (hpi : -err ≤ ∑ i, a.π i * a.x i) :
    -(μ.last * a.top) ≤
      (∑ i, -(μ.last * a.π i) * (a.o i - a.x i)) + μ.last * err := by
  have h := mul_le_mul_of_nonneg_left htop μ.last_nn
  have l := mul_le_mul_of_nonneg_left hpi μ.last_nn
  rw [Finset.mul_sum] at h l
  simp_rw [mul_sub, neg_mul, mul_assoc, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  linarith only [h, l]


omit [Fintype N] in
/-- Combining (6.6), (6.12), and the top row produces exactly the inner
product with the computable signed direction. -/
theorem direction_bound {q δ err : ℝ}
    (ha : ArmSlopes a)
    (hdiff : ∀ X, a.diff X ≤ q * ∑ i, a.m X i * a.o i)
    (hlocal : ∑ i, sparsePrice a μ q i * a.x i ≤ (∑ X, μ.sparse X * a.sb X) + δ)
    (htop : (∑ i, a.π i * a.o i) ≤ a.top)
    (hpi : -err ≤ ∑ i, a.π i * a.x i) :
    -special a μ ≤ pairing a μ q + δ + μ.last * err := by
  have hd := dense_signed a μ ha
  have hs := sparse_signed a μ hdiff hlocal
  have ht := top_signed a μ htop hpi
  have hpair : pairing a μ q =
      (∑ i, densePrice a μ i * (a.o i - a.x i)) +
      (∑ i, sparsePrice a μ q i * (a.o i - a.x i)) +
      (∑ i, -(μ.last * a.π i) * (a.o i - a.x i)) := by
    unfold pairing direction
    simp_rw [sub_eq_add_neg, add_mul, Finset.sum_add_distrib]
  rw [hpair]
  unfold special
  linarith only [hd, hs, ht]

theorem comparison {α target reward q δ e err : ℝ}
    (hid : identityAt a μ α) (hα : 0 ≤ α)
    (hw : target ≤ a.witness) (ht : a.t ≤ reward)
    (he : 0 ≤ e) (hn : ∀ n, -e ≤ a.ordinary n)
    (ha : ArmSlopes a)
    (hdiff : ∀ X, a.diff X ≤ q * ∑ i, a.m X i * a.o i)
    (hlocal : ∑ i, sparsePrice a μ q i * a.x i ≤ (∑ X, μ.sparse X * a.sb X) + δ)
    (htop : (∑ i, a.π i * a.o i) ≤ a.top)
    (hpi : -err ≤ ∑ i, a.π i * a.x i) :
    α * target ≤ reward + pairing a μ q + budget μ * e + δ + μ.last * err := by
  have hdual := dual_bound a μ hid he hn
  have hdir := direction_bound a μ ha hdiff hlocal htop hpi
  linarith only [ht, hdual, hdir, mul_le_mul_of_nonneg_left hw hα]

omit [Fintype I] in
theorem top_error {κ η V : ℝ}
    (hk : 0 ≤ κ) (hv : 0 ≤ V) (hcost : budget μ * κ ≤ η / 10) :
    μ.last * (κ * V) ≤ η * V / 10 := by
  have ht := mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right (dual_budget μ).2 hk).trans hcost) hv
  linarith only [ht]

/-- One pass, equation (6.1). The hypothesis hlocal is the weighted output of
the local search in (6.7). No nonspecial row is assumed to have exact slack. -/
theorem deterministic_pass {α η κ V cmp reward : ℝ}
    (hid : identityAt a μ α) (hα : 0 ≤ α)
    (hη : 0 ≤ η) (hk : 0 ≤ κ) (hv : 0 ≤ V)
    (hcost : budget μ * κ ≤ η / 10)
    (hw : (1 - 4 * η) * cmp ≤ a.witness) (ht : a.t ≤ reward)
    (hn : ∀ n, -(κ * V) ≤ a.ordinary n)
    (ha : ArmSlopes a)
    (hdiff : ∀ X, a.diff X ≤ (1 - η) * ∑ i, a.m X i * a.o i)
    (hlocal : ∑ i, sparsePrice a μ (1 - η) i * a.x i ≤
      (∑ X, μ.sparse X * a.sb X) + η * V / 4)
    (htop : (∑ i, a.π i * a.o i) ≤ a.top)
    (hpi : -(κ * V) ≤ ∑ i, a.π i * a.x i) :
    α * (1 - 4 * η) * cmp ≤ reward + pairing a μ (1 - η) + η * V := by
  have h := comparison a μ hid hα hw ht (mul_nonneg hk hv) hn ha hdiff hlocal htop hpi
  linarith only [h, top_error μ hk hv hcost, mul_le_mul_of_nonneg_right hcost hv,
    mul_nonneg hη hv]

/-- One randomized pass in §7.2 for ideal conditional means.
Here m is the sparse partial derivative Fᵢ and ξ=M/(M+L). -/
theorem randomized_pass {α η κ V cmp reward ξ : ℝ}
    (hid : identityAt a μ α) (hα : 0 ≤ α)
    (hk : 0 ≤ κ) (hv : 0 ≤ V)
    (hcost : budget μ * κ ≤ η / 10)
    (hw : (1 - η) * cmp ≤ a.witness) (ht : a.t ≤ reward)
    (hn : ∀ n, 0 ≤ a.ordinary n)
    (ha : ArmSlopes a)
    (hdiff : ∀ X, a.diff X ≤ ξ * ∑ i, a.m X i * a.o i)
    (hs : ∀ X, a.sb X = ξ * ∑ i, a.m X i * a.x i)
    (htop : (∑ i, a.π i * a.o i) ≤ a.top)
    (hpi : -(κ * V) ≤ ∑ i, a.π i * a.x i) :
    α * (1 - η) * cmp ≤ reward + pairing a μ ξ + η * V / 10 := by
  have h := comparison a μ hid hα hw ht (e := 0) le_rfl
    (by simpa only [neg_zero] using hn) ha hdiff (δ := 0)
    (by rw [add_zero, sparse_exact a μ hs]) htop hpi
  linarith only [h, top_error μ hk hv hcost]
end Grid

end Tight.Compare

#print axioms Tight.Compare.deterministic_pass
#print axioms Tight.Compare.randomized_pass
#print axioms Tight.Compare.deterministic_average
#print axioms Tight.Compare.randomized_average
