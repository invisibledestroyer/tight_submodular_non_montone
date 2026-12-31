import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Greedy approximate projection with a stopping test, as in the shorter guide.
    The only oracle for the feasible region maximizes a linear form. -/
noncomputable section
namespace Tight.Outer
open Finset
set_option maxHeartbeats 800000
abbrev Vec (n : ℕ) := Fin n → ℝ
variable {n : ℕ}

def gap (u v x : Vec n) : ℝ := ∑ i, u i * (v i - x i)
def sq (v x : Vec n) : ℝ := ∑ i, (v i - x i)^2
def mix (x y : Vec n) (a : ℝ) : Vec n := fun i => x i + a * (y i - x i)
def target (x u : Vec n) (h : ℝ) : Vec n := fun i => x i + h * u i

structure Region (n : ℕ) where
  mem : Vec n → Prop
  start : mem 0
  cube : ∀ x, mem x → ∀ i, 0 ≤ x i ∧ x i ≤ 1
  convex : ∀ x y, mem x → mem y → ∀ a, 0 ≤ a → a ≤ 1 → mem (mix x y a)
  best : Vec n → Vec n
  valid : ∀ u, mem (best u)
  optimal : ∀ u x y, mem y → gap u y x ≤ gap u (best u) x

variable (P : Region n)

lemma sq_nonneg (x y : Vec n) : 0 ≤ sq x y :=
  sum_nonneg fun i _ => pow_two_nonneg (x i - y i)

lemma diameter {x y : Vec n} (hx : P.mem x) (hy : P.mem y) : sq x y ≤ n := by
  calc
    sq x y ≤ ∑ _ : Fin n, (1:ℝ) := by
      apply sum_le_sum
      intro i _
      obtain ⟨a,b⟩ := P.cube x hx i
      obtain ⟨c,d⟩ := P.cube y hy i
      nlinarith [mul_nonneg (show 0 ≤ 1 + (x i - y i) by linarith)
        (show 0 ≤ 1 - (x i - y i) by linarith)]
    _ = _ := by simp

theorem movement (z y v : Vec n) (a : ℝ) :
    sq z (mix y v a) = sq z y - 2*a*gap (z-y) v y + a^2*sq v y := by
  simp only [sq, mix, gap, Pi.sub_apply, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  ring

def loop (z : Vec n) (a : ℝ) : ℕ → Vec n → Vec n
  | 0, y => y
  | k+1, y =>
    let v := P.best (z-y)
    if gap (z-y) v y ≤ n*a then y else loop z a k (mix y v a)

/-- Fuel bounds the number of greedy calls. The potential guarantees the test
    even when the recursion ends by exhausting the fuel. -/
theorem stop {z o : Vec n} (ho : P.mem o) {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    (k : ℕ) {y : Vec n} (hy : P.mem y) (hr : sq z y ≤ k * (n:ℝ) * a^2) :
    let w := loop P z a k y
    P.mem w ∧ gap (z-w) o w ≤ n*a := by
  induction k generalizing y with
  | zero =>
    refine ⟨hy, ?_⟩
    simp only [loop]
    have h := movement z y o a
    simp only [Nat.cast_zero, zero_mul] at hr
    apply le_of_mul_le_mul_left _ (show 0 < 2*a by positivity)
    nlinarith only [hr,h,sq_nonneg z (mix y o a),mul_le_mul_of_nonneg_left
      (diameter P ho hy) (pow_two_nonneg a), show 0 ≤ (n:ℝ)*a^2 by positivity]
  | succ k ih =>
    simp only [loop]
    split
    · exact ⟨hy, (P.optimal _ _ _ ho).trans (by assumption)⟩
    · rename_i h
      apply ih (P.convex _ _ hy (P.valid _) _ ha.le ha1)
      rw [movement]
      rw [Nat.cast_succ] at hr
      nlinarith only [hr, mul_lt_mul_of_pos_left (lt_of_not_ge h) ha,
        mul_le_mul_of_nonneg_left (diameter P (P.valid (z-y)) hy) (pow_two_nonneg a)]

lemma distance (z y o : Vec n) :
    sq y o + sq z y = sq z o + 2 * gap (z-y) o y := by
  simp only [sq,gap,Pi.sub_apply,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  ring

lemma step_distance (x u o : Vec n) (h : ℝ) :
    sq (target x u h) o = sq x o - 2*h*gap u o x + sq (target x u h) x := by
  simp only [sq,target,gap,mul_sum,← sum_sub_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  ring

lemma step_start (x u : Vec n) (hu : ∀ i, |u i| ≤ 1) (h : ℝ) :
    sq (target x u h) x ≤ n*h^2 := by
  calc
    _ ≤ ∑ _ : Fin n, h^2 := by
      apply sum_le_sum
      intro i _
      obtain ⟨a,b⟩ := abs_le.mp (hu i)
      simp only [target,add_sub_cancel_left,mul_pow]
      exact mul_le_of_le_one_right (pow_two_nonneg h) (by nlinarith)
    _ = _ := by simp

def project (s : ℕ) (x u : Vec n) : Vec n :=
  loop P (target x u (1/s)) ((1/(s:ℝ))^2/2) (4*s^2) x

theorem project_spec {s : ℕ} (hs : 0 < s) {x o u : Vec n} (hx : P.mem x)
    (ho : P.mem o) (hu : ∀ i, |u i| ≤ 1) :
    let w := project P s x u
    P.mem w ∧ (s:ℝ)^2 * sq w o ≤ s^2 * sq x o - 2*s*gap u o x + 2*n := by
  have hs' : (1:ℝ) ≤ s := by exact_mod_cast hs
  have hs0 : 0 < (s:ℝ) := by positivity
  let h := 1/(s:ℝ)
  have hh : 0 < h := by unfold h; positivity
  have hh1 : h ≤ 1 := (div_le_iff₀ hs0).mpr (by linarith)
  have h0 := step_start x u hu h
  have h1 : sq (target x u h) x ≤ ((4*s^2 : ℕ):ℝ)*n*(h^2/2)^2 := by
    refine h0.trans ?_
    push_cast
    unfold h
    apply le_of_eq
    field_simp
    ring
  obtain ⟨hv,hg⟩ := stop P ho (by positivity) (by nlinarith) _ hx h1
  let w := project P s x u
  change gap (target x u h - w) o w ≤ n*(h^2/2) at hg
  refine ⟨hv, ?_⟩
  have hw : sq w o ≤ sq x o - 2*h*gap u o x + 2*n*h^2 := by
    linarith only [distance (target x u h) w o, sq_nonneg (target x u h) w,
      step_distance x u o h, hg, h0]
  refine (mul_le_mul_of_nonneg_left hw (pow_two_nonneg (s:ℝ))).trans ?_
  apply le_of_eq
  unfold h
  field_simp


/-- A trajectory may depend on all the previous observations. The unit vectors
    are the directions divided by a common positive scale K. -/
structure Run (s : ℕ) (x u : ℕ → Vec n) : Prop where
  initial : x 0 = 0
  bounded : ∀ t < s^2, ∀ i, |u t i| ≤ 1
  update : ∀ t < s^2, x (t+1) = project P s (x t) (u t)

variable {P} {s : ℕ} {x u : ℕ → Vec n} {o : Vec n}

theorem Run.potential (run : Run P s x u) (hs : 0 < s) (ho : P.mem o)
    {k : ℕ} (hk : k ≤ s^2) :
    P.mem (x k) ∧
    2*(s:ℝ) * (∑ t ∈ range k, gap (u t) o (x t)) + (s:ℝ)^2 * sq (x k) o
      ≤ (s:ℝ)^2*n + 2*n*k := by
  induction k with
  | zero =>
    rw [run.initial]
    refine ⟨P.start, ?_⟩
    simpa using mul_le_mul_of_nonneg_left (diameter P P.start ho) (pow_two_nonneg (s:ℝ))
  | succ k ih =>
    obtain ⟨hm, he⟩ := ih (Nat.le_of_succ_le hk)
    obtain ⟨hm', he'⟩ := project_spec P hs hm ho (run.bounded k hk)
    rw [run.update k hk]
    refine ⟨hm', ?_⟩
    rw [sum_range_succ, Nat.cast_succ]
    linarith only [he, he']

/-- Summing the *actual* directional payments gives error ≤ η V per
    iteration on every single trajectory. -/
theorem Run.budget (run : Run P s x u) (hs : 0 < s) (ho : P.mem o)
    {K η V : ℝ} (hK : 0 ≤ K) (hscale : 3*K*n ≤ 2*s*η*V) :
    (∑ t ∈ range (s^2), K * gap (u t) o (x t)) ≤ (s:ℝ)^2 * (η * V) := by
  obtain ⟨_,he⟩ := run.potential hs ho (le_refl (s^2))
  rw [Nat.cast_pow] at he
  have ht := mul_nonneg (pow_two_nonneg (s:ℝ)) (sq_nonneg (x (s^2)) o)
  rw [← mul_sum]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2*s by positivity)
  linarith only [mul_le_mul_of_nonneg_left (show
    2*(s:ℝ) * (∑ t ∈ range (s^2), gap (u t) o (x t)) ≤ 3*(s:ℝ)^2*n by
      linarith only [he,ht]) hK, mul_le_mul_of_nonneg_right hscale (pow_two_nonneg (s:ℝ))]

lemma paper_scale {Λ B V η : ℝ} (hΛ : 0 ≤ Λ) (hB : 0 ≤ B) (hBV : B ≤ V)
    (h : 4*Λ*n^2 ≤ s*η) :
    3*(Λ*n*B)*n ≤ 2*s*η*V := by
  have hV := hB.trans hBV
  linarith only [mul_le_mul_of_nonneg_right h hV,
    mul_le_mul_of_nonneg_left hBV (show 0 ≤ Λ*(n:ℝ)^2 by positivity),
    show 0 ≤ Λ*(n:ℝ)^2*V by positivity]

end Tight.Outer
