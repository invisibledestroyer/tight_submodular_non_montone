import DenseArmLine
import DenseArmPrefix

/-! Lower and upper secant bounds with error estimates independent of |U|. -/
noncomputable section
namespace Tight.DenseArm
open Finset Compare Sampling
variable {I : Type} [DecidableEq I] {P : (I → ℝ) → ℝ} {B a h δ q E Y : ℝ}
    {v : I → ℝ} {U : Finset I} {l : List I} {k : Finset I → ℝ}

lemma cmp_div {a b c d ε t : ℝ} (h₁ : |a-b| ≤ ε) (h₂ : |c-d| ≤ ε) (ht : 0 < t) :
    (a-c)/t ≤ (b-d)/t + 2*ε/t := by
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by linarith only [(abs_le.mp h₁).2,(abs_le.mp h₂).1]) ht.le

lemma cmp_rev {a b ε : ℝ} (h : |a-b| ≤ ε) : |b-a| ≤ ε := by rwa [abs_sub_comm]

structure Base (P : (I → ℝ) → ℝ) (v : I → ℝ) (k : Finset I → ℝ) (l : List I)
    (B a h δ q E : ℝ) : Prop where
  plane : LineSupport P
  bound : ∀ x, ProbVec x → 0 ≤ P x ∧ P x ≤ B
  prob : ProbVec v
  inside : Interior v l.toFinset a
  pos : 0 < a
  step : 0 < δ
  short : δ ≤ a
  fine : δ ≤ h
  rate : 0 < q
  small : q ≤ 1
  sub : Submodular k
  unique : l.Nodup
  near : ∀ A ⊆ l.toFinset, |k A - P (bump v A (q*δ))| ≤ E

variable (b : Base P v k l B a h δ q E) (hu : U ⊆ l.toFinset)
include b

lemma Base.close : |k ∅ - P v| ≤ E := by simpa using b.near ∅ (empty_subset _)

lemma Base.mass : 0 ≤ q*δ ∧ q*δ ≤ a :=
  ⟨mul_nonneg b.rate.le b.step.le,(mul_le_of_le_one_left b.step.le b.small).trans b.short⟩

include hu
lemma Base.shift : ProbVec (bump v U (q*δ)) :=
  bump_prob b.prob (b.inside.mono hu) ((neg_nonpos.mpr b.pos.le).trans b.mass.1) b.mass.2

theorem Base.upper (hb : ProbVec (bump v U (-(q*h))))
    (ht : |Y - P (bump v U (-(q*h)))| ≤ E) :
    (∑ i ∈ U, scaled k δ l i) ≤ (k ∅ - Y)/h + 2*E/δ + 2*E/h := by
  have hh := b.step.trans_le b.fine
  have he := b.plane.split b.prob (b.shift hu) hb b.mass.1 (mul_nonneg b.rate.le hh.le)
  have hm : (P (bump v U (q*δ)) - P v)/δ ≤
      (P v - P (bump v U (-(q*h))))/h := by
    rw [div_le_div_iff₀ b.step hh]
    apply le_of_mul_le_mul_left _ b.rate
    linarith only [he]
  have h₁ := (sandwich b.sub b.step b.unique U hu).2
  have h₂ := cmp_div (b.near U hu) b.close b.step
  have h₃ := cmp_div (cmp_rev b.close) (cmp_rev ht) hh
  linarith only [h₁,h₂,h₃,hm]

theorem Base.lower (hb : ProbVec (bump v U (q*h)))
    (ht : |Y - P (bump v U (q*h))| ≤ E) :
    (Y - k ∅)/h ≤ (∑ i ∈ U, scaled k δ l i) + 2*E/δ +
      2*(δ*B/a)/h + 2*E/h := by
  have hh := b.step.trans_le b.fine
  let T := l.toFinset \ U
  let v' := bump v T (q*δ)
  have ht' : T ⊆ l.toFinset := sdiff_subset
  have inT : Interior v T a := b.inside.mono ht'
  have inT' : Interior (bump v U (q*h)) T a := by
    intro i hi
    simpa only [bump, if_neg (mem_sdiff.mp hi).2,add_zero] using inT i hi
  have bt : ProbVec v' := b.shift ht'
  have he : bump v' U (q*δ) = bump v l.toFinset (q*δ) := bump_split _ hu _
  have bu : ProbVec (bump v' U (q*h)) := by
    unfold v'
    rw [bump_comm]
    exact bump_prob hb inT' ((neg_nonpos.mpr b.pos.le).trans b.mass.1) b.mass.2
  have hch := b.plane.chord bt (show ProbVec (bump v' U (q*δ)) by
    rw [he]; exact b.shift (Finset.Subset.refl _)) bu b.mass.1
      (mul_le_mul_of_nonneg_left b.fine b.rate.le)
  rw [he] at hch
  have hm : (P (bump v' U (q*h)) - P v')/h ≤
      (P (bump v l.toFinset (q*δ)) - P v')/δ := by
    rw [div_le_div_iff₀ hh b.step]
    apply le_of_mul_le_mul_left _ b.rate
    linarith only [hch]
  have hB : 0 ≤ B := (b.bound v b.prob).1.trans (b.bound v b.prob).2
  have hq : q*δ*B/a ≤ δ*B/a := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left b.step.le b.small) hB) b.pos.le
  have hv : |P v' - P v| ≤ δ*B/a :=
    (b.plane.change b.bound b.prob inT b.pos b.mass.1 b.mass.2).trans hq
  have hv' : |P (bump v' U (q*h)) - P (bump v U (q*h))| ≤ δ*B/a := by
    unfold v'
    rw [bump_comm]
    exact (b.plane.change b.bound hb inT' b.pos b.mass.1 b.mass.2).trans hq
  have h₁ := (sandwich b.sub b.step b.unique U hu).1
  have h₂ : (P (bump v l.toFinset (q*δ)) - P v')/δ ≤
      (k l.toFinset - k T)/δ + 2*E/δ :=
    cmp_div (cmp_rev (b.near _ (Finset.Subset.refl _))) (cmp_rev (b.near T ht')) b.step
  have h₃ := cmp_div (cmp_rev hv') (cmp_rev hv) hh
  have h₄ := cmp_div ht b.close hh
  unfold T at h₂
  linarith only [h₁,h₂,h₃,h₄,hm]

end Tight.DenseArm
#print axioms Tight.DenseArm.Base.upper
#print axioms Tight.DenseArm.Base.lower
