import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# A twice differentiable cutoff on a logarithmic scale

Average quintic steps on adjacent dyadic intervals. Only one summand can
contribute nonzero derivatives at a given point. The first two weighted
derivatives of the sum therefore have bounds independent of the number
of steps, and the average has arbitrarily small weighted derivatives.
-/

noncomputable section
namespace Tight.Step
open Set Filter Topology

private def glue (a : ℝ) (f g : ℝ → ℝ) (x : ℝ) : ℝ := if x ≤ a then f x else g x

private theorem glue_deriv {a : ℝ} {f g df dg : ℝ → ℝ}
    (hf : ∀ t, HasDerivAt f (df t) t) (hg : ∀ t, HasDerivAt g (dg t) t)
    (he : f a = g a) (hd : df a = dg a) (x : ℝ) :
    HasDerivAt (glue a f g) (glue a df dg x) x := by
  rcases lt_trichotomy x a with h | rfl | h
  · rw [show glue a df dg x = df x by simp [glue, h.le]]
    apply (hf x).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds h] with t ht
    exact if_pos (le_of_lt ht)
  · rw [show glue x df dg x = df x by simp [glue]]
    have h₁ : HasDerivWithinAt (glue x f g) (df x) (Iic x) x :=
      (hf x).hasDerivWithinAt.congr (fun _ ht => if_pos ht) (if_pos le_rfl)
    have h₂ : HasDerivWithinAt (glue x f g) (df x) (Ici x) x := by
      rw [hd]
      refine (hg x).hasDerivWithinAt.congr ?_ (by simpa [glue] using he)
      intro t ht
      rcases eq_or_lt_of_le (mem_Ici.mp ht) with rfl | h
      · simpa [glue] using he
      · exact if_neg h.not_ge
    simpa only [Iic_union_Ici, hasDerivWithinAt_univ] using h₁.union h₂
  · rw [show glue a df dg x = dg x by simp [glue, h.not_ge]]
    apply (hg x).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds h] with t ht
    exact if_neg (mem_Ioi.mp ht).not_ge

private def p (x : ℝ) := x*x*x*(10+x*(6*x-15))
private def p₁ (x : ℝ) := 30*x*x*(1-x)*(1-x)
private def p₂ (x : ℝ) := 60*x*(1-x)*(1-2*x)

private theorem dp (t : ℝ) : HasDerivAt p (p₁ t) t := by
  have d := hasDerivAt_id' t
  have h := ((d.mul d).mul d).mul ((d.mul ((d.const_mul 6).sub_const 15)).const_add 10)
  convert h using 1
  simp only [p₁, Pi.mul_apply]
  ring

private theorem dp₁ (t : ℝ) : HasDerivAt p₁ (p₂ t) t := by
  have d := hasDerivAt_id' t
  have e := (hasDerivAt_const t (1 : ℝ)).sub d
  have h := (((d.const_mul 30).mul d).mul e).mul e
  convert h using 1
  simp only [p₂, Pi.mul_apply, Pi.sub_apply]
  ring

private def h := glue 1 (glue 0 (fun _ => 0) p) (fun _ => 1)
private def h₁ := glue 1 (glue 0 (fun _ => 0) p₁) (fun _ => 0)
private def h₂ := glue 1 (glue 0 (fun _ => 0) p₂) (fun _ => 0)

private theorem dh (x : ℝ) : HasDerivAt h (h₁ x) x :=
  glue_deriv (glue_deriv (fun t => hasDerivAt_const t 0) dp (by norm_num [p])
    (by norm_num [p₁])) (fun t => hasDerivAt_const t 1) (by norm_num [glue, p])
    (by norm_num [glue, p₁]) x

private theorem dh₁ (x : ℝ) : HasDerivAt h₁ (h₂ x) x :=
  glue_deriv (glue_deriv (fun t => hasDerivAt_const t 0) dp₁ (by norm_num [p₁])
    (by norm_num [p₂])) (fun t => hasDerivAt_const t 0) (by norm_num [glue, p₁])
    (by norm_num [glue, p₂]) x

private theorem left {x : ℝ} (hx : x ≤ 0) : h x = 0 ∧ h₁ x = 0 ∧ h₂ x = 0 := by
  simp [h, h₁, h₂, glue, hx, hx.trans zero_le_one]

private theorem right {x : ℝ} (hx : 1 ≤ x) : h x = 1 ∧ h₁ x = 0 ∧ h₂ x = 0 := by
  rcases eq_or_lt_of_le hx with rfl | h'
  · norm_num [h, h₁, h₂, glue, p, p₁, p₂]
  · simp [h, h₁, h₂, glue, h'.not_ge]

private theorem bounds (x : ℝ) :
    (0 ≤ h x ∧ h x ≤ 1) ∧ |h₁ x| ≤ 30 ∧ |h₂ x| ≤ 60 := by
  rcases le_or_gt x 0 with hx | hx
  · obtain ⟨a,b,c⟩ := left hx
    norm_num [a,b,c]
  rcases le_or_gt 1 x with hy | hy
  · obtain ⟨a,b,c⟩ := right hy
    norm_num [a,b,c]
  have hz := sub_pos.mpr hy
  have hz' : 1-x ≤ 1 := by linarith
  have hm : |1-2*x| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  simp only [h, h₁, h₂, glue, if_pos hy.le, if_neg hx.not_ge, p, p₁, p₂]
  refine ⟨⟨?_,?_⟩, ?_, ?_⟩
  · rw [show 10+x*(6*x-15) = 1+3*(1-x)+6*(1-x)^2 by ring]
    positivity
  · rw [← sub_nonneg, show 1 - x*x*x*(10+x*(6*x-15)) =
      (1-x)^3 * (1+3*x+6*x^2) by ring]
    positivity
  · rw [abs_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_right (by positivity) hz').trans
      ((mul_le_of_le_one_right (by positivity) hz').trans
        ((mul_le_of_le_one_right (by positivity) hy.le).trans
          (mul_le_of_le_one_right (by norm_num) hy.le)))
  · rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 60*x*(1-x))]
    exact (mul_le_of_le_one_right (by positivity) hm).trans
      ((mul_le_of_le_one_right (by positivity) hz').trans
        (mul_le_of_le_one_right (by norm_num) hy.le))

/-- The staircase rises by one on every dyadic interval in its support.
Its unscaled weighted derivative bounds stay constant as n grows. -/
private theorem staircase (n : ℕ) :
    ∃ (F D E : ℝ → ℝ) (δ : ℝ), 0 < δ ∧
      (∀ t, HasDerivAt F (D t) t) ∧
      (∀ t, HasDerivAt D (E t) t) ∧
      (∀ t, 0 ≤ F t ∧ F t ≤ n) ∧
      (∀ t, t < δ → F t = 0) ∧
      (∀ t, 1 ≤ t → F t = n ∧ D t = 0 ∧ E t = 0) ∧
      (∀ t, 0 ≤ t → |D t| * t ≤ 240 ∧ |E t| * t^2 ≤ 240) := by
  induction n with
  | zero =>
    refine ⟨fun _ => 0, fun _ => 0, fun _ => 0, 1, zero_lt_one,
      fun t => hasDerivAt_const t 0, fun t => hasDerivAt_const t 0, ?_, ?_, ?_, ?_⟩
    all_goals intros; norm_num
  | succ n ih =>
    obtain ⟨F,D,E,δ,hδ,hF,hD,hr,hz,hp,hb⟩ := ih
    have dbl (t : ℝ) : HasDerivAt (fun x => 2*x) 2 t := by
      simpa using (hasDerivAt_id' t).const_mul 2
    refine ⟨fun t => h (2*t-1) + F (2*t),
      fun t => h₁ (2*t-1)*2 + D (2*t)*2,
      fun t => h₂ (2*t-1)*2*2 + E (2*t)*2*2,
      min (1/2) (δ/2), by positivity, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t
      exact ((dh (2*t-1)).comp t ((dbl t).sub_const 1)).add ((hF (2*t)).comp t (dbl t))
    · intro t
      exact (((dh₁ (2*t-1)).comp t ((dbl t).sub_const 1)).mul_const 2).add
        (((hD (2*t)).comp t (dbl t)).mul_const 2)
    · intro t
      obtain ⟨ha,ha'⟩ := (bounds (2*t-1)).1
      obtain ⟨hc,hc'⟩ := hr (2*t)
      refine ⟨add_nonneg ha hc, ?_⟩
      rw [Nat.cast_succ]
      linarith
    · intro t ht
      obtain ⟨ha,hc⟩ := lt_min_iff.mp ht
      simp only [(left (show 2*t-1 ≤ 0 by linarith)).1, hz (2*t) (by linarith), add_zero]
    · intro t ht
      obtain ⟨ha,ha',ha''⟩ := right (show 1 ≤ 2*t-1 by linarith)
      obtain ⟨hc,hc',hc''⟩ := hp (2*t) (by linarith)
      simp [ha,ha',ha'',hc,hc',hc'',add_comm]
    · intro t ht
      rcases le_or_gt (2*t) 1 with hsmall | hlarge
      · obtain ⟨_,ha,hc⟩ := left (sub_nonpos.mpr hsmall)
        obtain ⟨ha',hc'⟩ := hb (2*t) (by positivity)
        simp only [ha,hc,zero_mul,zero_add,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
        constructor <;> linarith only [ha',hc']
      obtain ⟨_,ha,hc⟩ := hp (2*t) hlarge.le
      simp only [ha,hc,zero_mul,add_zero,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
      rcases le_or_gt 1 t with hbig | hmid
      · obtain ⟨_,ha',hc'⟩ := right (show 1 ≤ 2*t-1 by linarith)
        norm_num [ha',hc']
      obtain ⟨ha',hc'⟩ := (bounds (2*t-1)).2
      refine ⟨(mul_le_of_le_one_right (by positivity) hmid.le).trans ?_,
        (mul_le_of_le_one_right (by positivity) (pow_le_one₀ ht hmid.le)).trans ?_⟩
      all_goals linarith

/-- A cutoff with an exact zero plateau of positive width and arbitrarily
small derivatives after weighting by the distance and its square. -/
theorem exists_scalar {ε : ℝ} (he : 0 < ε) :
    ∃ (g g' g'' : ℝ → ℝ) (δ : ℝ), 0 < δ ∧
      (∀ t, 0 ≤ t → HasDerivAt g (g' t) t) ∧
      (∀ t, 0 ≤ t → HasDerivAt g' (g'' t) t) ∧
      (∀ t, 0 ≤ t → 0 ≤ g t ∧ g t ≤ 1) ∧
      (∀ t, 0 ≤ t → t < δ → g t = 0) ∧
      (∀ t, 1 ≤ t → g t = 1) ∧
      (∀ t, 0 ≤ t → |g' t| * t ≤ ε) ∧
      (∀ t, 0 ≤ t → |g'' t| * t^2 ≤ ε) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (240 / ε)
  have hn' : 0 < (n : ℝ) := lt_trans (by positivity) hn
  have hne : (240 : ℝ) ≤ ε * n := by linarith only [(div_lt_iff₀ he).mp hn]
  obtain ⟨F,D,E,δ,hδ,hF,hD,hr,hz,hp,hb⟩ := staircase n
  refine ⟨fun t => F t / n, fun t => D t / n, fun t => E t / n, δ, hδ,
    fun t _ => (hF t).div_const _, fun t _ => (hD t).div_const _, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun t _ => ⟨div_nonneg (hr t).1 hn'.le, (div_le_one hn').mpr (hr t).2⟩
  · intro t _ ht
    simp only [hz t ht, zero_div]
  · intro t ht
    simp only [(hp t ht).1, div_self hn'.ne']
  · intro t ht
    rw [abs_div, abs_of_pos hn', div_mul_eq_mul_div, div_le_iff₀ hn']
    exact (hb t ht).1.trans hne
  · intro t ht
    rw [abs_div, abs_of_pos hn', div_mul_eq_mul_div, div_le_iff₀ hn']
    exact (hb t ht).2.trans hne

end Tight.Step
