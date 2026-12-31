import Balance
import Curvature
import Grid
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Lifting a grid to a smooth certificate, §9.5

Index 0 denotes the sparse pair, in (a,b) units. Hessian entries below are
second Fréchet derivatives applied to two coordinate vectors. Smooth
functions are represented by smooth extensions to the ambient space.
-/
noncomputable section
namespace Tight.Lift
open scoped ContDiff
open Balance

abbrev Index (d : ℕ) := Fin (d+1)
abbrev X (d : ℕ) := Point (Index d)
abbrev W (d : ℕ) := Params (Index d)
abbrev Axis (d : ℕ) := Index d × Bool
abbrev ListQ (d : ℕ) := Index d → ℚ

variable {d : ℕ}

def unitVec (i : Axis d) : X d :=
  fun j => if j = i.1 then (if i.2 then (1,0) else (0,1)) else (0,0)

def entry (F : X d → ℝ) (x : X d) (i j : Axis d) : ℝ :=
  fderiv ℝ (fderiv ℝ F) x (unitVec i) (unitVec j)

lemma entry_add {F G : X d → ℝ} (hf : ContDiff ℝ ∞ F) (hg : ContDiff ℝ ∞ G)
    (x : X d) (i j : Axis d) :
    entry (F+G) x i j = entry F x i j + entry G x i j := by
  have he : fderiv ℝ (F+G) = fderiv ℝ F + fderiv ℝ G :=
    funext fun y => fderiv_add (hf.differentiable (by simp) y) (hg.differentiable (by simp) y)
  unfold entry
  rw [he, fderiv_add ((hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x)
    ((hg.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x)]
  rfl

lemma entry_sub {F G : X d → ℝ} (hf : ContDiff ℝ ∞ F) (hg : ContDiff ℝ ∞ G)
    (x : X d) (i j : Axis d) :
    entry (F-G) x i j = entry F x i j - entry G x i j := by
  have he : fderiv ℝ (F-G) = fderiv ℝ F - fderiv ℝ G :=
    funext fun y => fderiv_sub (hf.differentiable (by simp) y) (hg.differentiable (by simp) y)
  unfold entry
  rw [he, fderiv_sub ((hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x)
    ((hg.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x)]
  rfl

def sparse : Index d → Bool := fun i => decide (i = 0)
def rates (p : ListQ d) : W d := fun i => (p i : ℝ)
def valid (p : ListQ d) : Prop := ∀ i, 0 < rates p i ∧ rates p i < 1
def box (p : ListQ d) (x : X d) : Prop :=
  ∀ i, 0 ≤ (x i).1 ∧ (x i).1 ≤ 1 ∧ 0 ≤ (x i).2 ∧
    (x i).2 ≤ if i = 0 then (1 - rates p i) / rates p i else 1

def full (p : ListQ d) (w : W d) : Prop :=
  ∀ i, 0 ≤ w i ∧ w i ≤ if i = 0 then 1 / rates p i else 1
def feasible (p : ListQ d) (w : W d) : Prop :=
  ∀ i, 0 ≤ w i ∧ w i ≤ if i = 0 then 1 else rates p i
def witness (d : ℕ) : X d := fun _ => (1,0)
def T (p : ListQ d) := diagonal sparse (rates p)
def πq (p : ListQ d) := project sparse (rates p)
def total (w : W d) : ℝ := ∑ i : Fin d, w i.succ

lemma project_T (p : ListQ d) (w : W d) : πq p (T p w) = w := by
  unfold πq T
  rw [← line_zero _ _ _ 0, project_line]

lemma box_witness {p : ListQ d} (hp : valid p) : box p (witness d) := by
  intro i
  refine ⟨zero_le_one, le_rfl, le_rfl, ?_⟩
  split
  · exact div_nonneg (sub_nonneg.mpr (hp i).2.le) (hp i).1.le
  · exact zero_le_one

lemma total_bounds (w : W d)
    (h : ∀ i : Fin d, 0 ≤ w i.succ ∧ w i.succ ≤ 1) :
    0 ≤ total w ∧ total w ≤ d := by
  unfold total
  refine ⟨Finset.sum_nonneg (fun i _ => (h i).1), ?_⟩
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => (h i).2)

lemma projected_bounds {p : ListQ d} (hp : valid p) {x : X d} (hx : box p x) :
    0 ≤ πq p x 0 ∧ 0 ≤ total (πq p x) ∧ total (πq p x) ≤ d := by
  constructor
  · simpa [πq, project, sparse] using add_nonneg (hx 0).1 (hx 0).2.2.1
  apply total_bounds
  intro i
  obtain ⟨hx₁,hx₂,hx₃,hx₄⟩ := hx i.succ
  rw [if_neg (Fin.succ_ne_zero i)] at hx₄
  obtain ⟨hq,hq'⟩ := hp i.succ
  have hn := sub_nonneg.mpr hq'.le
  simp only [πq,project,sparse, Fin.succ_ne_zero,decide_false,Bool.false_eq_true,↓reduceIte]
  refine ⟨add_nonneg (mul_nonneg hq.le hx₁) (mul_nonneg hn hx₃), ?_⟩
  linarith only [mul_le_mul_of_nonneg_left hx₂ hq.le, mul_le_mul_of_nonneg_left hx₄ hn]

lemma feasible_bounds {p : ListQ d} (hp : valid p) {w : W d} (hw : feasible p w) :
    0 ≤ w 0 ∧ w 0 ≤ 1 ∧ 0 ≤ total w ∧ total w ≤ d := by
  refine ⟨(hw 0).1, by simpa using (hw 0).2, total_bounds w ?_⟩
  intro i
  have hs : w i.succ ≤ rates p i.succ := by simpa using (hw i.succ).2
  exact ⟨(hw i.succ).1, hs.trans (hp i.succ).2.le⟩

/-! Padding on the entire box and on the feasible diagonal. -/

def P₁ (K B : ℝ) (w : W d) : ℝ :=
  K * (1 - Real.exp (-(w 0 / B)) + w 0 / B * (d - total w))
def P₂ (τ : ℝ) (w : W d) : ℝ :=
  τ * (1 + (1 - Real.exp (-(w 0 + total w))) + (1 - Real.exp (-total w)))
def cstar (d : ℕ) (μ B : ℝ) : ℝ := μ^2 * Real.exp (-(4*B + d))

lemma exp_bound {t : ℝ} (ht : 0 ≤ t) : 0 ≤ 1 - Real.exp (-t) ∧
    1 - Real.exp (-t) ≤ t ∧ 1 - Real.exp (-t) ≤ 1 := by
  have h := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
  exact ⟨sub_nonneg.mpr h, by linarith only [Real.add_one_le_exp (-t)],
    sub_le_self _ (Real.exp_pos _).le⟩

lemma P₁_nonneg {K B : ℝ} (hk : 0 ≤ K) (hb : 0 < B) {w : W d}
    (hr : 0 ≤ w 0) (hw : total w ≤ d) : 0 ≤ P₁ K B w := by
  have h := div_nonneg hr hb.le
  exact mul_nonneg hk (add_nonneg (exp_bound h).1 (mul_nonneg h (sub_nonneg.mpr hw)))

lemma P₁_upper {K B : ℝ} (hk : 0 ≤ K) (hb : 0 < B) {w : W d}
    (hr : 0 ≤ w 0) (hr' : w 0 ≤ 1) (hw : 0 ≤ total w) :
    P₁ K B w ≤ K*(1+d)/B := by
  have h := div_nonneg hr hb.le
  have h' := div_le_div_of_nonneg_right hr' hb.le
  calc
    _ ≤ K*(1 / B + 1 / B * d) := by
      apply mul_le_mul_of_nonneg_left _ hk
      linarith only [(exp_bound h).2.1, h', mul_nonneg h hw,
        mul_le_mul_of_nonneg_right h' (Nat.cast_nonneg d)]
    _ = _ := by ring

lemma P₂_bounds {τ : ℝ} (ht : 0 ≤ τ) {w : W d}
    (hr : 0 ≤ w 0) (hw : 0 ≤ total w) :
    τ ≤ P₂ τ w ∧ P₂ τ w ≤ 3*τ := by
  have h₁ := exp_bound (add_nonneg hr hw)
  have h₂ := exp_bound hw
  unfold P₂
  constructor
  · linarith only [mul_nonneg ht h₁.1, mul_nonneg ht h₂.1]
  · linarith only [mul_le_mul_of_nonneg_left h₁.2.2 ht, mul_le_mul_of_nonneg_left h₂.2.2 ht]

lemma cstar_bounds {μ B : ℝ} (hμ : 0 < μ) (hμ' : μ ≤ 1) (hb : 0 < B) :
    0 < cstar d μ B ∧ cstar d μ B ≤ 1 := by
  have hh : 0 ≤ 4*B + d := by positivity
  exact ⟨mul_pos (pow_pos hμ _) (Real.exp_pos _), mul_le_one₀ (pow_le_one₀ hμ.le hμ')
    (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hh))⟩

/-- An entry is controlled by strict curvature either on the compact part
or when both of its coordinates are dense. -/
def controlled (p : ListQ d) (B : ℝ) (x : X d) (i j : Axis d) : Prop :=
  πq p x 0 ≤ 4*B ∨ (i.1 ≠ 0 ∧ j.1 ≠ 0)

def weight (p : ListQ d) (i : Axis d) : ℝ :=
  if i.1 = 0 then 0 else if i.2 then rates p i.1 else 1 - rates p i.1
def speed (p : ListQ d) (i : Axis d) : ℝ := if i.1 = 0 then 1 else weight p i

def P₂entry (p : ListQ d) (τ : ℝ) (w : W d) (i j : Axis d) : ℝ :=
  -τ * (Real.exp (-(w 0 + total w)) * (speed p i * speed p j)
    + Real.exp (-total w) * (weight p i * weight p j))

lemma P₂_sign {p : ListQ d} {μ τ B : ℝ} (hp : valid p) (ht : 0 ≤ τ)
    (hb : 0 < B) (hm : 0 < μ) (hm' : μ ≤ 1)
    (hmq : ∀ i, i ≠ 0 → μ ≤ rates p i ∧ μ ≤ 1 - rates p i)
    {x : X d} (hx : box p x) (i j : Axis d) :
    P₂entry p τ (πq p x) i j ≤ 0 ∧
      (controlled p B x i j → P₂entry p τ (πq p x) i j ≤ -(cstar d μ B * τ)) := by
  let w := πq p x
  have hw : total w ≤ d := (projected_bounds hp hx).2.2
  have hw₁ (k : Axis d) (h : k.1 ≠ 0) : μ ≤ weight p k := by
    unfold weight
    rw [if_neg h]
    split
    · exact (hmq _ h).1
    · exact (hmq _ h).2
  have hw₂ (k : Axis d) : 0 ≤ weight p k := by
    by_cases h : k.1 = 0
    · simp [weight, h]
    · exact hm.le.trans (hw₁ k h)
  have hs (k : Axis d) : μ ≤ speed p k := by
    unfold speed
    split
    · exact hm'
    · exact hw₁ k ‹_›
  have hs₀ (k : Axis d) := hm.le.trans (hs k)
  have hA := mul_nonneg (Real.exp_pos (-(w 0 + total w))).le (mul_nonneg (hs₀ i) (hs₀ j))
  have hB := mul_nonneg (Real.exp_pos (-total w)).le (mul_nonneg (hw₂ i) (hw₂ j))
  refine ⟨mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) (add_nonneg hA hB), ?_⟩
  intro h
  unfold P₂entry
  rw [neg_mul, neg_le_neg_iff, mul_comm (cstar d μ B)]
  apply mul_le_mul_of_nonneg_left _ ht
  unfold cstar
  rw [mul_comm, sq]
  rcases h with h | ⟨hi,hj⟩
  · change w 0 ≤ 4*B at h
    exact le_add_of_le_of_nonneg
      (mul_le_mul (Real.exp_le_exp.mpr (neg_le_neg (add_le_add h hw)))
        (mul_le_mul (hs i) (hs j) hm.le (hs₀ i)) (mul_nonneg hm.le hm.le)
        (Real.exp_pos _).le) hB
  · exact le_add_of_nonneg_of_le hA
      (mul_le_mul (Real.exp_le_exp.mpr (neg_le_neg (show total w ≤ 4*B+d by linarith)))
        (mul_le_mul (hw₁ i hi) (hw₁ j hj) hm.le (hw₂ i)) (mul_nonneg hm.le hm.le)
        (Real.exp_pos _).le)

/-! The assumptions below are the individual estimates, before their
errors are combined. G, Y, D and ell are G(ψ(b),z), ψ(b), d₀ and l
pulled back to the common box, respectively. -/
structure Data (d : ℕ) where
  p : ListQ d
  G : X d → ℝ
  Y : X d → ℝ
  D : X d → ℝ
  ell : X d → ℝ
  N : ℝ
  η : ℝ
  L : ℝ
  h : ℝ
  σ : ℝ
  cp : ℝ
  cpη : ℝ
  K : ℝ
  B : ℝ
  τ : ℝ
  κ : ℝ
  μ : ℝ
  c₁ : ℝ
  c₂ : ℝ
  c₃ : ℝ
  ρ : ℝ

namespace Data
variable (A : Data d)

def q := rates A.p 0
def margin := cstar d A.μ A.B * A.τ
def error := 3*((d : ℝ)+1)*(A.c₂*(A.h + A.σ) + A.c₃*A.q)
def Rρ (a : ℝ) := A.ρ * (1 - Real.exp (-(a/A.ρ)))
def V (x : X d) := A.G x + A.κ * A.Y x + (x 0).1 * A.D x +
  A.Rρ (x 0).1 * (A.ell x - A.D x)
def pad₁ (x : X d) := P₁ A.K A.B (πq A.p x)
def pad₂ (x : X d) := P₂ A.τ (πq A.p x)
def corr (x : X d) := ∑ i, coefficient sparse (rates A.p) x i *
  defect sparse (rates A.p) A.V (πq A.p x) i
def F := A.V + A.pad₁ - A.corr + A.pad₂

lemma rewrite_F (x : X d) :
    A.F x = corrected sparse (rates A.p) A.V x + A.pad₁ x + A.pad₂ x := by
  change A.V x + A.pad₁ x - A.corr x + A.pad₂ x =
    (A.V x - A.corr x) + A.pad₁ x + A.pad₂ x
  ring

lemma diagonal_value (w : W d) :
    A.F (T A.p w) = A.V (T A.p w) + P₁ A.K A.B w + P₂ A.τ w := by
  rw [A.rewrite_F, pad₁, pad₂, project_T]
  unfold T
  rw [preserve_diagonal]

lemma balance (w : W d) (i : Index d)
    (hd : DifferentiableAt ℝ (fun t => A.V (line sparse (rates A.p) w i t)) 0) :
    HasDerivAt (fun t => A.F (line sparse (rates A.p) w i t)) 0 0 := by
  simp_rw [A.rewrite_F, add_assoc]
  exact balance_with_padding sparse (rates A.p) A.V w
    (fun v => P₁ A.K A.B v + P₂ A.τ v) i hd

end Data

structure Estimates (A : Data d) (t δ : ℝ) : Prop where
  hp : valid A.p
  hμ : 0 < A.μ
  hμ' : A.μ ≤ 1
  hμq : ∀ i, i ≠ 0 → A.μ ≤ rates A.p i ∧ A.μ ≤ 1 - rates A.p i
  hK : 0 ≤ A.K
  hB : 0 < A.B
  hτ : 0 < A.τ
  hκ : 0 < A.κ
  hρ : 0 < A.ρ
  hη : 0 < A.η
  hη' : A.η < 1/8
  hL : 2 ≤ A.L
  ht : t ≤ 1
  hcp : 0 ≤ A.cp
  -- The value estimates from (8.5), (9.2)–(9.4).
  values : ∀ x, box A.p x → 0 ≤ A.G x ∧ 0 ≤ A.Y x ∧ 0 ≤ A.D x ∧
    A.D x ≤ A.ell x ∧ A.ell x ≤ A.N
  hG : ∀ w, feasible A.p w →
    A.G (T A.p w) ≤ (1 + A.cp*A.η)*t + A.cpη*(A.h+A.σ) ∧
    A.Y (T A.p w) ≤ 1
  hH : (1 - 2*A.η)^2 * (1 - 2*A.η/A.L) ≤ A.G (witness d) + A.D (witness d)
  -- Smooth extensions and the separate estimates from §§9.3–9.5.
  smoothV : ContDiff ℝ ∞ A.V
  smooth₁ : ContDiff ℝ ∞ A.pad₁
  smooth₂ : ContDiff ℝ ∞ A.pad₂
  smoothR : ContDiff ℝ ∞ A.corr
  transverse : ∀ w, full A.p w → ∀ i,
    DifferentiableAt ℝ (fun t => A.V (line sparse (rates A.p) w i t)) 0
  first : ∀ x, box A.p x → ∀ i j, ∃ u, Curvature.FirstPad u ∧
    entry (A.V + A.pad₁) x i j ≤ u + if πq A.p x 0 ≤ 4*A.B then A.c₁*A.ρ else 0
  correction : ∀ x, box A.p x → |A.corr x| ≤ A.error ∧
    ∀ i j, |entry A.corr x i j| ≤ A.error ∧
      (¬controlled A.p A.B x i j → entry A.corr x i j = 0)
  second : ∀ x, box A.p x → ∀ i j,
    entry A.pad₂ x i j = P₂entry A.p A.τ (πq A.p x) i j
  -- The individual margins of §9.5.
  cp_small : A.cp*A.η ≤ δ/8
  η_small : 5*A.η ≤ δ/4
  pad_small : A.K*(1+d)/A.B ≤ δ/8
  τ_small : 3*A.τ ≤ δ/8
  κ_small : A.κ ≤ δ/8
  grid_small : A.cpη*(A.h + A.σ) ≤ δ/8
  dense_small : 3*((d : ℝ)+1)*A.c₂*(A.h + A.σ) ≤ A.margin/8
  ρ_small : A.c₁*A.ρ ≤ A.margin/4
  sparse_small : 3*((d : ℝ)+1)*A.c₃*A.q ≤ A.margin/8
  q_small : A.q*A.N ≤ δ/8

lemma T_feasible {p : ListQ d} (hp : valid p) {w : W d} (hw : feasible p w) :
    box p (T p w) := by
  intro i
  obtain ⟨hq,hq'⟩ := hp i
  obtain ⟨hw₀,hw₁⟩ := hw i
  by_cases hi : i = 0
  · rw [if_pos hi] at hw₁
    simp only [T, diagonal, sparse, hi, decide_true, ↓reduceIte]
    subst i
    have hn := sub_nonneg.mpr hq'.le
    refine ⟨mul_nonneg hq.le hw₀, mul_le_one₀ hq'.le hw₀ hw₁,
      mul_nonneg hn hw₀, ?_⟩
    apply (le_div_iff₀ hq).mpr
    rw [mul_assoc]
    exact mul_le_of_le_one_right hn (mul_le_one₀ hw₁ hq.le hq'.le)
  · rw [if_neg hi] at hw₁
    simp only [T, diagonal, sparse, hi, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact ⟨hw₀, hw₁.trans hq'.le, hw₀, hw₁.trans hq'.le⟩

lemma witness_factor {η L : ℝ} (he : 0 < η) (he' : η < 1/8) (hl : 2 ≤ L) :
    1 - 5*η ≤ (1-2*η)^2 * (1-2*η/L) := by
  have h₁ : 1-4*η ≤ (1-2*η)^2 := by linarith only [sq_nonneg η]
  have h₂ : 2*η/L ≤ η := (div_le_iff₀ (by linarith : 0 < L)).mpr
    (by linarith only [mul_le_mul_of_nonneg_left hl he.le])
  have h₃ := mul_le_mul h₁ (sub_le_sub_left h₂ 1)
    (show 0 ≤ 1-η by linarith) (sq_nonneg _)
  linarith only [h₃, sq_nonneg η]

namespace Estimates
variable {A : Data d} {t δ : ℝ} (E : Estimates A t δ)
include E

lemma smooth : ContDiff ℝ ∞ A.F :=
  ((E.smoothV.add E.smooth₁).sub E.smoothR).add E.smooth₂

lemma margins : 0 ≤ A.margin ∧ A.margin ≤ A.τ ∧ A.error ≤ A.margin/4 := by
  have h := cstar_bounds (d := d) E.hμ E.hμ' E.hB
  refine ⟨mul_nonneg h.1.le E.hτ.le, mul_le_of_le_one_left E.hτ.le h.2, ?_⟩
  unfold Data.error
  linarith only [E.dense_small, E.sparse_small]

lemma rho_bounds {a : ℝ} (ha : 0 ≤ a) : 0 ≤ A.Rρ a ∧ A.Rρ a ≤ a := by
  have h := exp_bound (div_nonneg ha E.hρ.le)
  refine ⟨mul_nonneg E.hρ.le h.1, ?_⟩
  exact (mul_le_mul_of_nonneg_left h.2.1 E.hρ.le).trans_eq
    (mul_div_cancel₀ a E.hρ.ne')

lemma V_lower {x : X d} (hx : box A.p x) :
    A.G x + (x 0).1 * A.D x ≤ A.V x := by
  obtain ⟨_,hy,_,hd,_⟩ := E.values x hx
  unfold Data.V
  linarith only [mul_nonneg E.hκ.le hy,
    mul_nonneg (E.rho_bounds (hx 0).1).1 (sub_nonneg.mpr hd)]

lemma F_ge_V {x : X d} (hx : box A.p x) : A.V x ≤ A.F x := by
  obtain ⟨hr,hw,hw'⟩ := projected_bounds E.hp hx
  have h₁ : 0 ≤ A.pad₁ x := P₁_nonneg E.hK E.hB hr hw'
  have h₂ : A.τ ≤ A.pad₂ x := (P₂_bounds E.hτ.le hr hw).1
  have hc := (le_abs_self _).trans (E.correction x hx).1
  change A.V x ≤ A.V x + A.pad₁ x - A.corr x + A.pad₂ x
  linarith only [h₁,h₂,hc,E.margins.2.1,E.margins.2.2,E.hτ]

lemma nonneg (x : X d) (hx : box A.p x) : 0 ≤ A.F x := by
  obtain ⟨hg,_,hd,_,_⟩ := E.values x hx
  exact (add_nonneg hg (mul_nonneg (hx 0).1 hd)).trans ((E.V_lower hx).trans (E.F_ge_V hx))

lemma witness_lower (hδ : 0 < δ) : 1 - δ ≤ A.F (witness d) := by
  have hx := box_witness E.hp
  have h := (E.V_lower hx).trans (E.F_ge_V hx)
  simp only [witness, one_mul] at h
  have h' := (witness_factor E.hη E.hη' E.hL).trans E.hH
  exact (show 1-δ ≤ 1-5*A.η by linarith only [hδ,E.η_small]).trans (h'.trans h)

lemma V_upper {w : W d} (hw : feasible A.p w) :
    A.V (T A.p w) ≤ t + 4*δ/8 := by
  let x := T A.p w
  have hx := T_feasible E.hp hw
  obtain ⟨_,_,hd,hl,hn⟩ := E.values x hx
  obtain ⟨hg,hy⟩ := E.hG w hw
  have ha : (x 0).1 ≤ A.q := by
    have hr := (feasible_bounds E.hp hw).2.1
    simpa [x,T,diagonal,sparse,Data.q] using
      (mul_le_of_le_one_right (E.hp 0).1.le hr)
  have hR := mul_le_mul_of_nonneg_right (E.rho_bounds (hx 0).1).2 (sub_nonneg.mpr hl)
  have hN := mul_le_mul ha hn (hd.trans hl) (E.hp 0).1.le
  have ht := mul_le_mul_of_nonneg_left E.ht (mul_nonneg E.hcp E.hη.le)
  have hκ := mul_le_mul_of_nonneg_left hy E.hκ.le
  unfold Data.V
  linarith only [hR,hN,hg,ht,hκ,E.cp_small,E.grid_small,E.κ_small,E.q_small]

lemma diagonal_upper (w : W d) (hw : feasible A.p w) :
    A.F (T A.p w) ≤ t + 6*δ/8 := by
  obtain ⟨hr,hr',hw',_⟩ := feasible_bounds E.hp hw
  rw [A.diagonal_value]
  have h₁ := (P₁_upper E.hK E.hB hr hr' hw').trans E.pad_small
  have h₂ := (P₂_bounds E.hτ.le hr hw').2.trans E.τ_small
  linarith only [E.V_upper hw,h₁,h₂]

lemma signs (x : X d) (hx : box A.p x) (i j : Axis d) : entry A.F x i j ≤ 0 := by
  obtain ⟨u,hu,hu'⟩ := E.first x hx i j
  obtain ⟨hr,hr'⟩ := (E.correction x hx).2 i j
  obtain ⟨hp,hp'⟩ := P₂_sign E.hp E.hτ.le E.hB E.hμ E.hμ' E.hμq hx i j
  unfold Data.F
  rw [entry_add (F := A.V + A.pad₁ - A.corr)
      ((E.smoothV.add E.smooth₁).sub E.smoothR) E.smooth₂,
    entry_sub (F := A.V + A.pad₁) (E.smoothV.add E.smooth₁) E.smoothR, E.second x hx]
  by_cases h : controlled A.p A.B x i j
  · have h₁ : entry (A.V + A.pad₁) x i j ≤ A.margin/4 := by
      split at hu'
      · linarith only [hu',hu.nonpos,E.ρ_small]
      · linarith only [hu',hu.nonpos,E.margins.1]
    have h₂ : P₂entry A.p A.τ (πq A.p x) i j ≤ -A.margin := hp' h
    linarith only [h₁,h₂,(abs_le.mp hr).1,E.margins.1,E.margins.2.2]
  · rw [if_neg (fun hc => h (Or.inl hc))] at hu'
    linarith only [hu',hu.nonpos,hr' h,hp]

end Estimates

/-- Input from the smooth approximation part of Lemma 3. In (a,b) units,
the approximating certificate has value U at the witness and maximum M
at some feasible diagonal w. Only value errors at those two points enter. -/
def Approx (scores : Set ℝ) : Prop :=
  ∀ (d : ℕ) (p : ListQ d) (F : X d → ℝ), valid p → ContDiff ℝ ∞ F →
    (∀ x, box p x → 0 ≤ F x) →
    (∀ x, box p x → ∀ i j, entry F x i j ≤ 0) →
    (∀ w, full p w → ∀ i,
      HasDerivAt (fun t => F (line sparse (rates p) w i t)) 0 0) →
    0 < F (witness d) →
    ∀ ε : ℝ, 0 < ε → ∃ M U : ℝ, M/U ∈ scores ∧ |U-F (witness d)| ≤ ε ∧
      ∃ w, feasible p w ∧ |M-F (T p w)| ≤ ε

/-- Existence of an admissible grid and a collection of estimates for the
particular state. The smoothing width A.η may differ from the pass precision. -/
def Fine {State G : Type*} (D : Grid.Scheme State G) : Prop :=
  ∀ η : ℚ, 0 < (η : ℝ) → (η : ℝ) < 1/4 →
    ∀ c : State, ∀ δ : ℝ, 0 < δ → δ < 1/2 →
      ∃ g, D.legal η c g ∧ ∃ (d : ℕ) (A : Data d), Estimates A (D.lp η c g) δ

lemma score_below {scores : Set ℝ} {M W b : ℝ} (hm : 0 ≤ M) (hw : 0 < W)
    (hb : M < b * W)
    (approx : ∀ ε : ℝ, 0 < ε → ∃ m u : ℝ, m/u ∈ scores ∧ |u-W| ≤ ε ∧ m ≤ M + ε) :
    ∃ r ∈ scores, r < b := by
  have hpos : 0 < b := pos_of_mul_pos_left (hm.trans_lt hb) hw.le
  have hp : 0 < b+1 := by linarith
  let ε := min (W/2) ((b*W-M)/(b+1)/2)
  have he : 0 < ε := lt_min (by linarith) (half_pos (div_pos (sub_pos.mpr hb) hp))
  have he₁ : ε ≤ W/2 := min_le_left _ _
  have he₂ : ε < (b*W-M)/(b+1) :=
    lt_of_le_of_lt (min_le_right _ _) (half_lt_self (div_pos (sub_pos.mpr hb) hp))
  obtain ⟨m,u,hr,hu,hm'⟩ := approx ε he
  have hu' := (abs_le.mp hu).1
  refine ⟨m/u, hr, (div_lt_iff₀ (by linarith only [hw,he₁,hu'] : 0 < u)).mpr ?_⟩
  linarith only [hm', (lt_div_iff₀ hp).mp he₂, mul_le_mul_of_nonneg_left hu' hpos.le]

theorem of_estimates {State G : Type*} {d : Grid.Scheme State G} {scores : Set ℝ}
    (grids : Fine d) (approx : Approx scores) : Grid.Lift d scores := by
  intro η hη hη' c δ hδ hδ'
  obtain ⟨g,hg,n,A,E⟩ := grids η hη hη' c δ hδ hδ'
  have hw := E.witness_lower hδ
  have hp : 0 < A.F (witness n) := by linarith
  let M := d.lp η c g + 6*δ/8
  have hm : 0 ≤ M := by
    have hf : feasible A.p 0 := by
      intro i
      refine ⟨le_rfl, ?_⟩
      split
      · exact zero_le_one
      · exact (E.hp i).1.le
    exact (E.nonneg _ (T_feasible E.hp hf)).trans (E.diagonal_upper _ hf)
  refine ⟨g,hg,M,A.F (witness n),by unfold M; linarith,hw,?_⟩
  intro b hb
  apply score_below hm hp hb
  intro ε he
  obtain ⟨m,u,hr,hu,w,hf,hm'⟩ :=
    approx n A.p A.F E.hp E.smooth E.nonneg E.signs
      (fun w h i => A.balance w i (E.transverse w h i)) hp ε he
  have h : A.F (T A.p w) ≤ M := E.diagonal_upper w hf
  exact ⟨m,u,hr,hu,by linarith only [h,(abs_le.mp hm').2]⟩

end Tight.Lift
