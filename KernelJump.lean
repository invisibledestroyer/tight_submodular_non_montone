import KernelShift

/-! 对有界可测的 S 及允许变号的紧支撑权 K 积分平移差。
    只在 K 的非零集要求逐点比较。 -/
noncomputable section
namespace Tight.Kernel
open MeasureTheory Set Filter
variable {ι : Type} [Fintype ι] {K : Vec ι → ℝ}

def jump (S : Vec ι → ℝ) (s x : Vec ι) := S (x-s) - S (x+s)

lemma Regular.jump_integrable (h : Regular K) {S : Vec ι → ℝ}
    (hm : Measurable S) {M : ℝ} (hb : ∀ x, |S x| ≤ M) (s : Vec ι) :
    Integrable (fun x => |K x| * jump S s x) := by
  have he : Measurable (jump S s) :=
    (hm.comp (measurable_id.sub measurable_const)).sub (hm.comp (measurable_id.add measurable_const))
  exact h.abs.weighted he (M := M + M) fun x =>
    (abs_sub _ _).trans (add_le_add (hb _) (hb _))

def JumpCost (K : Vec ι → ℝ) (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ (S : Vec ι → ℝ) (M : ℝ), Measurable S → (∀ x, |S x| ≤ M) →
    ∀ s : Vec ι, ‖s‖ ≤ 1 → (∫ x, |K x| * jump S s x) ≤ C * M * ‖s‖

lemma Regular.jump_cost (h : Regular K) : ∃ C, JumpCost K C := by
  obtain ⟨L,hL,hq⟩ := h.abs.shift_bound
  refine ⟨2*L,mul_nonneg (by norm_num) hL,?_⟩
  intro S M hm hb s hs
  have hh := hq S M hm hb (-s) (by simpa using hs)
  simp only [norm_neg,← sub_eq_add_neg] at hh
  have hl := h.abs.weighted (F := fun x => S (x-s))
    (hm.comp (measurable_id.sub measurable_const)) (fun _ => hb _)
  have hr := h.abs.weighted (F := fun x => S (x+s))
    (hm.comp (measurable_id.add measurable_const)) (fun _ => hb _)
  simp only [jump,mul_sub,integral_sub hl hr]
  linarith only [(abs_le.mp hh).2,(abs_le.mp (hq S M hm hb s hs)).1]

variable {S F : Vec ι → ℝ} {s : Vec ι} {M C : ℝ}

lemma JumpCost.signed (hc : JumpCost K C) (h : Regular K) (hm : Measurable S)
    (hb : ∀ x, |S x| ≤ M) (hs : ‖s‖ ≤ 1)
    (he : ∀ x, K x ≠ 0 → |F x| ≤ jump S s x) :
    |∫ x, K x * F x| ≤ C*M*‖s‖ := by
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (h.jump_integrable hm hb s) ?_).trans (hc.2 S M hm hb s hs)
  exact Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs,abs_mul]
    by_cases hx : K x = 0
    · simp [hx]
    exact mul_le_mul_of_nonneg_left (he x hx) (abs_nonneg _)

lemma JumpCost.upper (hc : JumpCost K C) (h : Regular K) (hm : Measurable S)
    (hb : ∀ x, |S x| ≤ M) (hs : ‖s‖ ≤ 1)
    (hn : ∀ x, 0 ≤ K x) (hf : Continuous F)
    (he : ∀ x, K x ≠ 0 → F x ≤ jump S s x) :
    (∫ x, K x * F x) ≤ C*M*‖s‖ := by
  have hi : Integrable (fun x => K x * F x) :=
    (h.1.mul hf).integrable_of_hasCompactSupport h.2.1.mul_right
  refine (integral_mono hi (h.jump_integrable hm hb s) ?_).trans (hc.2 S M hm hb s hs)
  intro x
  simp only [abs_of_nonneg (hn x)]
  by_cases hx : K x = 0
  · simp [hx]
  exact mul_le_mul_of_nonneg_left (he x hx) (hn x)

def trim (M : ℝ) (S : Vec ι → ℝ) (x : Vec ι) : ℝ := max (-M) (min M (S x))

omit [Fintype ι] in
lemma trim_measurable (hm : Measurable S) (M : ℝ) : Measurable (trim M S) :=
  measurable_const.max (measurable_const.min hm)

omit [Fintype ι] in
lemma trim_bound (hM : 0 ≤ M) (S : Vec ι → ℝ) (x : Vec ι) : |trim M S x| ≤ M :=
  abs_le.mpr ⟨le_max_left _ _,max_le (neg_le_self hM) (min_le_left _ _)⟩

omit [Fintype ι] in
lemma trim_eq {x : Vec ι} (h : |S x| ≤ M) : trim M S x = S x := by
  rw [trim,min_eq_right (abs_le.mp h).2,max_eq_right (abs_le.mp h).1]

lemma jump_trim {x : Vec ι} (hl : |S (x-s)| ≤ M) (hr : |S (x+s)| ≤ M) :
    jump (trim M S) s x = jump S s x := by
  rw [jump,trim_eq hl,trim_eq hr,jump]

end Tight.Kernel
#print axioms Tight.Kernel.Regular.jump_cost
#print axioms Tight.Kernel.JumpCost.signed
#print axioms Tight.Kernel.JumpCost.upper
