import LiftStrict

noncomputable section
namespace Tight.Repair
set_option linter.unusedSectionVars false
open Certificate Hardness Set
open scoped ContDiff
variable {I : Type} [Fintype I] [DecidableEq I]
variable {q : I → ℚ} {f g : E I → ℝ} {ε : ℝ}

def DR2 (f : E I → ℝ) := ∀ x ∈ cube I, ∀ i j : A I, D (axis j) (D (axis i) f) x ≤ 0

lemma partial2 (hf : Smooth f) (i j : A I) :
    partialAt (partialAt f i) j = D (axis j) (D (axis i) f) := by
  rw [partial_eq hf, partial_eq (smD hf _)]

variable [Nonempty I]

theorem strict_margin (hq : Good q) (hf : Smooth f) (hp : ∀ x ∈ cube I, 0 ≤ f x)
    (hd : DR2 f) (hb : Bal q f) (he : 0 < ε) :
    ∃ a : ℝ, 0 < a ∧ ∀ g : E I → ℝ, RatPoly g → Bound 3 a (fun x => g x - f x) →
      ∃ J : Strict I, J.q = q ∧ ∀ x ∈ cube I, |J.J x - f x| ≤ ε := by
  obtain ⟨t,ht,ht',a,ha,he₁,he₂,he₃⟩ := margin hq he
  refine ⟨a,ha,?_⟩
  intro g hg h
  have hr := rat_R q hg
  have hs := poly_smooth hr
  have htq := poly_smooth (rat_pad q)
  have htp : Smooth (fun x => (t:ℝ) * pad q x) := contDiff_const.mul htq
  have herr := repair_error hf (poly_smooth hg) hq hb ha.le h
  let P := fun x => R q g x + (t:ℝ) * pad q x
  have hP : RatPoly P := hr.add ((RatPoly.rational t).mul (rat_pad q))
  have hpos (x) (hx : x ∈ cube I) : 0 < P x := by
    unfold P
    linarith only [he₂, hp x hx, (abs_le.mp (herr.val x hx)).1,
      mul_le_mul_of_nonneg_left (pad_bounds hq hx).1 ht.le]
  have hess (i j : A I) (x) (hx : x ∈ cube I) :
      partialAt (partialAt P i) j x < 0 := by
    have h₂ := ((herr.2 i).2 j).val x hx
    rw [dsub hs hf, dsub (smD hs _) (smD hf _)] at h₂
    rw [partial2 (poly_smooth hP)]
    unfold P
    rw [dadd hs htp, dadd (smD hs _) (smD htp _), dscale htq, dscale (smD htq _)]
    simp only [pad_hess]
    linarith only [hd x hx i j, (abs_le.mp h₂).2, he₃ i j]
  have hb' (i : I) (w : I → ℝ) (hw : w ∈ Icc (0 : I → ℝ) 1) :
      (1-(q i:ℝ))*partialAt P (.inl i) (w,w) - (q i:ℝ)*partialAt P (.inr i) (w,w) = 0 := by
    rw [← normal_eq q (poly_smooth hP)]
    unfold P
    rw [dadd hs htp,dscale htq]
    simp only [pad_bal q i w hw,normal_eq q hs,balanced q hg]
    ring
  have hq' (i : I) : 0 < q i ∧ q i < 1 := by exact_mod_cast hq i
  refine ⟨⟨q,P,hP,hq',hpos,hess,hb'⟩,rfl,?_⟩
  intro x hx
  change |P x - f x| ≤ ε
  obtain ⟨h₁,h₂⟩ := abs_le.mp (herr.val x hx)
  obtain ⟨h₃,h₄⟩ := pad_bounds hq hx
  unfold P
  rw [abs_le]
  constructor <;> linarith only [he, he₁,ht',ht,h₁,h₂,mul_le_mul_of_nonneg_left h₃ ht.le,
    mul_le_mul_of_nonneg_left h₄ ht.le]

theorem max_score (J : Strict I) :
    ∃ w : I → ℝ, (∀ i, 0 ≤ w i ∧ w i ≤ (J.q i : ℝ)) ∧
      J.J (w,w) / J.J (1,0) ∈ scores := by
  let s := Icc (0 : I → ℝ) (fun i => (J.q i : ℝ))
  have hn : s.Nonempty := ⟨0, le_rfl,fun i => by
    change 0 ≤ (J.q i : ℝ); exact_mod_cast (J.density i).1.le⟩
  have hc : Continuous (fun w => J.J (w,w)) :=
    (Polynomial.continuous_poly J.rational).comp (continuous_id.prodMk continuous_id)
  obtain ⟨w,hw,hm⟩ := isCompact_Icc.exists_isMaxOn hn hc.continuousOn
  have hw' := fun i => And.intro (hw.1 i) (hw.2 i)
  refine ⟨w,hw',I,inferInstance,inferInstance,inferInstance,J,J.J (w,w),
    ⟨⟨w,hw',rfl⟩,?_⟩,rfl⟩
  rintro _ ⟨v,hv,rfl⟩
  exact hm (a := v) ⟨fun i => (hv i).1,fun i => (hv i).2⟩

theorem score_margin (hq : Good q) (hf : Smooth f) (hp : ∀ x ∈ cube I, 0 ≤ f x)
    (hd : DR2 f) (hb : Bal q f) (he : 0 < ε) :
    ∃ a : ℝ, 0 < a ∧ ∀ g : E I → ℝ, RatPoly g → Bound 3 a (fun x => g x - f x) →
      ∃ M U : ℝ, M/U ∈ scores ∧ |U-f (1,0)| ≤ ε ∧
        ∃ w : I → ℝ, (∀ i, 0 ≤ w i ∧ w i ≤ (q i : ℝ)) ∧ |M-f (w,w)| ≤ ε := by
  obtain ⟨a,ha,h⟩ := strict_margin hq hf hp hd hb he
  refine ⟨a,ha,?_⟩
  intro g hg hg'
  obtain ⟨J,hJ,hclose⟩ := h g hg hg'
  obtain ⟨w,hw,hs⟩ := max_score J
  rw [hJ] at hw
  have hl : (0 : I → ℝ) ≤ w := fun i => (hw i).1
  have hu : w ≤ (1 : I → ℝ) := fun i => (hw i).2.trans (hq i).2.le
  exact ⟨_,_,hs,hclose _ ⟨⟨zero_le_one,le_rfl⟩,⟨le_rfl,zero_le_one⟩⟩,
    w,hw,hclose _ ⟨⟨hl,hl⟩,⟨hu,hu⟩⟩⟩

#print axioms score_margin
end Tight.Repair
