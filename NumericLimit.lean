import FourTests
import Certificate

/-!
# The finite four tests and the upper limit in §11

Write n = 2m to enumerate precisely the allowed even sizes. The single
realization input below is the approximation of each finite mixture by
strict rational certificates. It is not a consequence of the four-test
minimax theorem alone.
-/
noncomputable section
namespace Tight.NumericLimit
open RatioBounds FourTests

def N (m : ℕ) : ℝ := 2 * m

def chi (m : ℕ) : ℝ := 1 - (1 - 1 / N m)^m

/-- The arguments b, x, a are the three diagonal probabilities of the
sparse, central and high-density pairs. A, B, D, L are mixture weights. -/
def diagonal (m : ℕ) (A B D L b x a : ℝ) : ℝ :=
  A * (N m * b * (1 - a)) + B * (2 * x * (1 - x)) +
  D * (a * (1 - x^2)) + L * (2 * (1 - x) * (1 - (1 - b)^m))

def witness (m : ℕ) (D : ℝ) : ℝ := 1 - D / N m

def feasible (m : ℕ) (b x a : ℝ) : Prop :=
  0 ≤ b ∧ b ≤ 1 / N m ∧ 0 ≤ x ∧ x ≤ 1/2 ∧ 0 ≤ a ∧ a ≤ 1 - 1 / N m

/-- Required input from the construction and strict rational approximation
of the finite tests. A score within ε from above of the maximum diagonal
ratio suffices, with the maximizing point as the three witnesses. No
assumption on the value of C, or on a limiting ratio, occurs here. -/
def Realized : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∀ A B D L, simplex A B D L → ∀ ε : ℝ, 0 < ε →
    ∃ s ∈ Certificate.scores, ∃ b x a, feasible m b x a ∧
      s ≤ diagonal m A B D L b x a / witness m D + ε

theorem size_bound (m : ℕ) (hm : 2 ≤ m) : 4 ≤ N m := by
  have h : (2 : ℝ) ≤ m := by exact_mod_cast hm
  unfold N
  linarith

/-- A two-sided, nonasymptotic estimate. Only exp(t) ≥ 1+t is used. -/
theorem chi_bounds (m : ℕ) (hm : 2 ≤ m) :
    χ ≤ chi m ∧ chi m ≤ χ + 1 / (2 * (N m - 1)) := by
  have hn := size_bound m hm
  have h0 : 0 < N m := by linarith
  have h1 : 0 < N m - 1 := by linarith
  have hbase : 0 ≤ 1 - 1 / N m := sub_nonneg.mpr ((div_le_one h0).mpr (by linarith))
  have hn2 : (m : ℝ) = N m / 2 := by unfold N; ring
  have hm1 : (m : ℝ) * (-(1 / N m)) = -(1 / 2) := by
    rw [hn2]
    field_simp
  have hm2 : (m : ℝ) * (-(1 / (N m - 1))) = -(1 / 2) - 1 / (2 * (N m - 1)) := by
    rw [hn2]
    field_simp
    ring
  constructor
  · have he : 1 - 1 / N m ≤ Real.exp (-(1 / N m)) := by
      linarith only [Real.add_one_le_exp (-(1 / N m))]
    have hp := pow_le_pow_left₀ hbase he m
    rw [← Real.exp_nat_mul, hm1] at hp
    exact sub_le_sub_left hp _
  · have he : Real.exp (-(1 / (N m - 1))) ≤ 1 - 1 / N m := by
      rw [Real.exp_neg, ← one_div, div_le_iff₀ (Real.exp_pos _)]
      have hh := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (1 / (N m - 1))) hbase
      refine le_trans ?_ hh
      apply le_of_eq
      field_simp
      ring
    have hp := pow_le_pow_left₀ (Real.exp_pos _).le he m
    rw [← Real.exp_nat_mul, hm2, sub_eq_add_neg, Real.exp_add] at hp
    have hE : E ≤ 1 := by linarith only [eBounds.2]
    have hEF : 0 < E := Real.exp_pos _
    have hstep := mul_le_mul_of_nonneg_left (Real.add_one_le_exp
      (-(1 / (2 * (N m - 1))))) hEF.le
    have hs := mul_le_mul_of_nonneg_right hE
      (show 0 ≤ 1 / (2 * (N m - 1)) by positivity)
    unfold chi χ E at *
    linarith only [hp, hstep, hs]

private theorem small {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, 2 ≤ n ∧ ∀ m : ℕ, n ≤ m → 1 / (N m - 1) < ε := by
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt hε
  refine ⟨k + 2, by omega, ?_⟩
  intro m hm
  have hc : (k : ℝ) + 2 ≤ m := by exact_mod_cast hm
  apply lt_of_le_of_lt _ hk
  apply one_div_le_one_div_of_le (by positivity)
  unfold N
  linarith only [hc, Nat.cast_nonneg (α := ℝ) k]

theorem chi_limit : Filter.Tendsto chi Filter.atTop (nhds χ) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨n,hn,he⟩ := small hε
  refine ⟨n, ?_⟩
  intro m hm
  obtain ⟨h,h'⟩ := chi_bounds m (hn.trans hm)
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h)]
  apply lt_of_le_of_lt _ (he m hm)
  have hp : 0 < N m - 1 := by linarith only [size_bound m (hn.trans hm)]
  exact (show chi m - χ ≤ 1 / (2 * (N m - 1)) by linarith only [h']).trans
    (one_div_le_one_div_of_le hp (by linarith only [hp]))

variable {m : ℕ} {A B D L a b x : ℝ}

/-- Keep the factor of the fourth test in the finite-size error. -/
theorem diagonal_bound (hm : 2 ≤ m) (hw : simplex A B D L)
    (hf : feasible m b x a) :
    diagonal m A B D L b x a ≤ score A B D L a x + 2 * L * (chi m - χ) := by
  obtain ⟨hA,_,_,hL,_⟩ := hw
  obtain ⟨_,hb,hx,hx',_,ha⟩ := hf
  have hn := size_bound m hm
  have h0 : 0 < N m := by linarith
  have hnb : N m * b ≤ 1 := by
    rw [mul_comm]
    exact (le_div_iff₀ h0).mp hb
  have ha' : 0 ≤ 1 - a := by linarith only [ha, one_div_pos.mpr h0]
  have hfirst := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hnb ha') hA
  have hx1 : 0 ≤ 1 - x := by linarith only [hx']
  have hpow := pow_le_pow_left₀
    (show 0 ≤ 1 - 1 / N m from sub_nonneg.mpr ((div_le_one h0).mpr (by linarith)))
    (sub_le_sub_left hb 1) m
  have hlast : 1 - (1 - b)^m ≤ chi m := sub_le_sub_left hpow _
  have hterm := mul_le_mul_of_nonneg_left hlast
    (mul_nonneg hL (show 0 ≤ 2 * (1 - x) by linarith only [hx1]))
  have hdrop := mul_nonneg (mul_nonneg hL hx) (sub_nonneg.mpr (chi_bounds m hm).1)
  unfold diagonal score
  linarith only [hfirst, hterm, hdrop]

theorem witness_lower (hm : 2 ≤ m) (hw : simplex A B D L) :
    1 / 2 ≤ witness m D := by
  obtain ⟨hA,hB,_,hL,hs⟩ := hw
  have hn := size_bound m hm
  have h : D / N m ≤ 1 / 2 := (div_le_iff₀ (by linarith only [hn])).mpr
    (by linarith only [hn,hA,hB,hL,hs])
  unfold witness
  linarith only [h]

theorem ratio_bound (hm : 2 ≤ m) (hw : simplex A B D L)
    (hf : feasible m b x a) (hscore : score A B D L a x ≤ β) :
    diagonal m A B D L b x a / witness m D ≤ β + 4 * (1 / (N m - 1)) := by
  have hd := diagonal_bound hm hw hf
  have hwit := witness_lower hm hw
  obtain ⟨hA,hB,hD,hL,hs⟩ := hw
  have hn := size_bound m hm
  have hn0 : 0 < N m := by linarith
  have hn1 : 0 < N m - 1 := by linarith
  have hD1 : D ≤ 1 := by linarith only [hs,hA,hB,hL]
  have hL1 : L ≤ 1 := by linarith only [hs,hA,hB,hD]
  obtain ⟨hc,hc'⟩ := chi_bounds m hm
  have herror : 2 * L * (chi m - χ) ≤ 1 / (N m - 1) := by
    have hstep := mul_le_mul_of_nonneg_right hL1 (sub_nonneg.mpr hc)
    have he : 2 * (1 / (2 * (N m - 1))) = 1 / (N m - 1) := by field_simp
    linarith only [hc', hstep, he]
  have hb : β ≤ 1 := by linarith only [betaBounds.2]
  have hfactor : β * (D / N m) ≤ 1 / (N m - 1) := by
    calc
      _ ≤ D / N m := mul_le_of_le_one_left (div_nonneg hD hn0.le) hb
      _ ≤ 1 / N m := div_le_div_of_nonneg_right hD1 hn0.le
      _ ≤ _ := one_div_le_one_div_of_le hn1 (by linarith)
  rw [div_le_iff₀ (show 0 < witness m D by linarith only [hwit])]
  have hscale := mul_le_mul_of_nonneg_left hwit (one_div_pos.mpr hn1).le
  unfold witness at hscale ⊢
  linarith only [hd, hscore, herror, hfactor, hscale]

/-- For every even size there is a uniform finite-size bound. The
approximation loss in the realization input is removed before taking the
limit in m. -/
theorem finite_upper (h : Realized) (m : ℕ) (hm : 2 ≤ m) :
    Certificate.C ≤ β + 4 * (1 / (N m - 1)) := by
  obtain ⟨A,B,D,L,hw,hs⟩ := FourTests.upper
  by_contra! hgt
  let ε := (Certificate.C - (β + 4 * (1 / (N m - 1)))) / 2
  have hε : 0 < ε := half_pos (sub_pos.mpr hgt)
  obtain ⟨s,hmem,b,x,a,hf,happrox⟩ := h m hm A B D L hw ε hε
  have hp : 0 < N m := by linarith only [size_bound m hm]
  have hbox : box a x :=
    ⟨hf.2.2.2.2.1, hf.2.2.2.2.2.trans (sub_le_self _ (one_div_pos.mpr hp).le),
      hf.2.2.1, hf.2.2.2.1⟩
  have hfin := ratio_bound hm hw hf (hs a x hbox)
  unfold ε at happrox
  linarith only [Certificate.glb.1 hmem, hfin, happrox, hgt]

/-- The conditional conclusion for the variational value of Definition 1.
The reverse inequality for C is not asserted here. -/
theorem upper (h : Realized) : Certificate.C ≤ RatioBounds.β := by
  by_contra! hgt
  have hgap : 0 < (Certificate.C - β) / 4 := by linarith only [hgt]
  obtain ⟨m,hm,he⟩ := small hgap
  linarith only [he m le_rfl, finite_upper h m hm]

theorem numerical_upper (h : Realized) :
    Certificate.C < 0.47043868138089445 := (upper h).trans_lt betaBounds.2

end Tight.NumericLimit
#print axioms Tight.NumericLimit.chi_limit
#print axioms Tight.NumericLimit.finite_upper
#print axioms Tight.NumericLimit.upper
