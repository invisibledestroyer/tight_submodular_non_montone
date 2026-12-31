import ProductInc

/-! A common supergradient on each nonnegative coordinate line suffices for
    the secant estimates in §6.3. -/
noncomputable section
namespace Tight.DenseArm
open Finset Compare Sampling
variable {I Ω : Type} [DecidableEq I] {P : (I → ℝ) → ℝ}
    {v : I → ℝ} {U : Finset I} {a δ h B : ℝ}

def bump (v : I → ℝ) (U : Finset I) (t : ℝ) (i : I) :=
  v i + if i ∈ U then t else 0

@[simp] lemma bump_empty (v : I → ℝ) (t : ℝ) : bump v ∅ t = v := by ext; simp [bump]
@[simp] lemma bump_zero (v : I → ℝ) (U : Finset I) : bump v U 0 = v := by ext; simp [bump]

lemma bump_mono (v : I → ℝ) (U : Finset I) {t t' : ℝ} (he : t ≤ t') :
    bump v U t ≤ bump v U t' := by
  intro i
  by_cases hi : i ∈ U <;> simp [bump,hi,he]

lemma bump_add (v : I → ℝ) (U : Finset I) (δ h : ℝ) :
    bump (bump v U δ) U h = bump v U (δ+h) := by
  ext i
  by_cases hi : i ∈ U <;> simp [bump,hi,add_assoc]

lemma bump_sub (v : I → ℝ) (U : Finset I) (δ h : ℝ) :
    bump (bump v U δ) U (h-δ) = bump v U h := by rw [bump_add,add_sub_cancel]

lemma bump_comm (v : I → ℝ) (U T : Finset I) (δ h : ℝ) :
    bump (bump v U δ) T h = bump (bump v T h) U δ := by
  ext i
  simp only [bump,add_right_comm]

lemma bump_split (v : I → ℝ) {U E : Finset I} (hs : U ⊆ E) (δ : ℝ) :
    bump (bump v (E \ U) δ) U δ = bump v E δ := by
  ext i
  by_cases hi : i ∈ U
  · simp [bump,hi,hs hi]
  simp [bump,hi]

def Interior (v : I → ℝ) (U : Finset I) (a : ℝ) :=
  ∀ i ∈ U, a ≤ v i ∧ v i ≤ 1-a

omit [DecidableEq I] in
lemma Interior.mono {T : Finset I} (hi : Interior v U a) (hs : T ⊆ U) :
    Interior v T a := fun i h => hi i (hs h)

lemma bump_prob (hv : ProbVec v) (hi : Interior v U a)
    (hl : -a ≤ δ) (hu : δ ≤ a) : ProbVec (bump v U δ) := by
  intro i
  by_cases h : i ∈ U
  · obtain ⟨h₁,h₂⟩ := hi i h
    rw [bump,if_pos h]
    constructor <;> linarith only [h₁,h₂,hl,hu]
  simpa only [bump,if_neg h,add_zero] using hv i

def LineSupport (P : (I → ℝ) → ℝ) : Prop :=
  ∀ v, ProbVec v → ∀ U, ∃ d : ℝ, ∀ t, ProbVec (bump v U t) →
    P (bump v U t) - P v ≤ t*d

theorem draw_support [Fintype I] {l : List I} (hl : Full l) {f : Finset I → ℝ}
    (hf : Submodular f) : LineSupport (fun x => draw l x f) := by
  intro x hx T
  refine ⟨∑ i ∈ T, partialValue l f x i, ?_⟩
  intro t ht
  rcases le_total 0 t with hn|hn
  · have he : x ≤ bump x T t := by simpa only [bump_zero] using bump_mono x T hn
    refine (draw_tangent hl hf hx ht he).2.trans_eq ?_
    rw [mul_sum]
    simp only [bump,add_sub_cancel_left,ite_mul,zero_mul,← sum_filter,
      filter_mem_eq_inter,univ_inter]
  have he : bump x T t ≤ x := by simpa only [bump_zero] using bump_mono x T hn
  have h := (draw_tangent hl hf ht hx he).1
  have hsum : (∑ i, (x i - bump x T t i) * partialValue l f x i) =
      -(t * ∑ i ∈ T, partialValue l f x i) := by
    rw [mul_sum,← sum_neg_distrib]
    simp only [bump,sub_add_cancel_left,neg_mul,ite_mul,zero_mul,
      sum_neg_distrib,← sum_filter,filter_mem_eq_inter,univ_inter]
  linarith only [h,hsum]

lemma LineSupport.avg [Fintype Ω] {μ : Ω → ℝ} (hw : ∀ o, 0 ≤ μ o)
    {S : Ω → (I → ℝ) → ℝ} (hs : ∀ o, LineSupport (S o)) :
    LineSupport (fun x => ∑ o, μ o * S o x) := by
  intro x hx T
  choose d hd using fun o => hs o x hx T
  refine ⟨∑ o, μ o * d o, ?_⟩
  intro t ht
  rw [← sum_sub_distrib,mul_sum]
  apply sum_le_sum
  intro o _
  rw [← mul_sub,mul_left_comm t]
  exact mul_le_mul_of_nonneg_left (hd o t ht) (hw o)

theorem LineSupport.split (hp : LineSupport P) (hv : ProbVec v)
    (hs : ProbVec (bump v U δ)) (ht : ProbVec (bump v U (-h)))
    (hδ : 0 ≤ δ) (hh : 0 ≤ h) :
    h * (P (bump v U δ) - P v) ≤ δ * (P v - P (bump v U (-h))) := by
  obtain ⟨d,hd⟩ := hp v hv U
  linarith only [mul_le_mul_of_nonneg_left (hd δ hs) hh,
    mul_le_mul_of_nonneg_left (hd (-h) ht) hδ]

theorem LineSupport.chord (hp : LineSupport P) (hv : ProbVec v)
    (hs : ProbVec (bump v U δ)) (ht : ProbVec (bump v U h))
    (hδ : 0 ≤ δ) (hh : δ ≤ h) :
    δ * (P (bump v U h) - P v) ≤ h * (P (bump v U δ) - P v) := by
  obtain ⟨d,hd⟩ := hp _ hs U
  have h₁ := hd (h-δ) (by rwa [bump_sub])
  have h₂ := hd (-δ) (by simpa only [bump_add,add_neg_cancel,bump_zero] using hv)
  rw [bump_sub] at h₁
  rw [bump_add,add_neg_cancel,bump_zero] at h₂
  linarith only [mul_le_mul_of_nonneg_left h₁ hδ, mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hh)]

theorem LineSupport.change (hp : LineSupport P) (hb : ∀ x, ProbVec x → 0 ≤ P x ∧ P x ≤ B)
    (hv : ProbVec v) (hv' : Interior v U a) (ha : 0 < a)
    (hδ : 0 ≤ δ) (hh : δ ≤ a) :
    |P (bump v U δ) - P v| ≤ δ*B/a := by
  have h0 := (hb _ hv).2
  have hl := bump_prob hv hv' (neg_nonpos.mpr ha.le |>.trans hδ) hh
  have hu := bump_prob hv hv' (neg_le_self ha.le) le_rfl
  have hd := bump_prob hv hv' le_rfl (neg_le_self ha.le)
  rw [le_div_iff₀ ha,mul_comm,show a * |P (bump v U δ) - P v| = |a * (P (bump v U δ) - P v)| from by rw [abs_mul,abs_of_pos ha]]
  apply abs_le.mpr
  constructor
  · linarith only [hp.chord hv hl hu hδ hh,
      mul_le_mul_of_nonneg_left (hb _ hu).1 hδ,mul_le_mul_of_nonneg_left h0 hδ]
  linarith only [hp.split hv hl hd hδ ha.le,
    mul_le_mul_of_nonneg_left (hb _ hd).1 hδ,mul_le_mul_of_nonneg_left h0 hδ]

end Tight.DenseArm
#print axioms Tight.DenseArm.draw_support
#print axioms Tight.DenseArm.LineSupport.change
