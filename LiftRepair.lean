import Polynomial
import Lift

noncomputable section
namespace Tight.Repair
open Hardness Certificate Set
open scoped ContDiff

variable {I : Type} [Fintype I] [DecidableEq I]
abbrev E (I : Type) := Pair I
abbrev A (I : Type) := I ⊕ I
abbrev Smooth (f : E I → ℝ) := ContDiff ℝ ∞ f

variable {f g : E I → ℝ}

lemma poly_smooth (h : RatPoly f) : Smooth f := by
  induction h with
  | rational => exact contDiff_const
  | left i => exact (contDiff_apply ℝ ℝ i).comp contDiff_fst
  | right i => exact (contDiff_apply ℝ ℝ i).comp contDiff_snd
  | add _ _ a b => exact a.add b
  | sub _ _ a b => exact a.sub b
  | mul _ _ a b => exact a.mul b

def D (v : E I) (f : E I → ℝ) (x : E I) := fderiv ℝ f x v

lemma smD (h : Smooth f) (v : E I) : Smooth (D v f) :=
  (h.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

lemma along (h : Smooth f) (x v : E I) (t : ℝ) :
    HasDerivAt (fun s : ℝ => f (x + s • v)) (D v f (x + t • v)) t := by
  have hl := ((hasDerivAt_id' t).smul_const v).const_add x
  simp only [one_smul] at hl
  exact (h.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hl

lemma partial_eq (h : Smooth f) (i : A I) : partialAt f i = D (axis i) f := by
  funext x
  simpa [partialAt] using (along h x (axis i) 0).deriv

lemma poly_sum {ι : Type} (s : Finset ι) (F : ι → E I → ℝ) (h : ∀ i, RatPoly (F i)) :
    RatPoly (fun x => ∑ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (RatPoly.rational (I := I) 0)
  | @insert a s ha ih => simpa [ha] using (h a).add ih

lemma poly_comp (h : RatPoly f) (L : E I → E I)
    (hu : ∀ i, RatPoly (fun x => (L x).1 i))
    (hv : ∀ i, RatPoly (fun x => (L x).2 i)) : RatPoly (fun x => f (L x)) := by
  induction h with
  | rational q => exact RatPoly.rational q
  | left i => exact hu i
  | right i => exact hv i
  | add _ _ a b => exact a.add b
  | sub _ _ a b => exact a.sub b
  | mul _ _ a b => exact a.mul b

variable (q : I → ℚ)

def avg (x : E I) (i : I) := (q i : ℝ) * x.1 i + (1 - (q i : ℝ)) * x.2 i

def proj : E I →L[ℝ] E I :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x => (avg q x, avg q x)
    map_add' := by intros; ext <;> simp [avg] <;> ring
    map_smul' := by intros; ext <;> simp [avg] <;> ring }

@[simp] lemma proj_diag (w : I → ℝ) : proj q (w,w) = (w,w) := by
  have hw : avg q (w,w) = w := by funext i; unfold avg; ring
  exact Prod.ext hw hw

def gap (i : I) (x : E I) := x.1 i - x.2 i
def normal (i : I) : E I :=
  (1 - (q i : ℝ)) • axis (.inl i) - (q i : ℝ) • axis (.inr i)

def fixTerm (f : E I → ℝ) (i : I) (x : E I) :=
  gap i x * D (normal q i) f (proj q x)

def R (f : E I → ℝ) (x : E I) := f x - ∑ i, fixTerm q f i x

lemma diag (f : E I → ℝ) (w : I → ℝ) : R q f (w,w) = f (w,w) := by
  simp [R, fixTerm, gap]

lemma normal_eq (h : Smooth f) (i : I) (x : E I) :
    D (normal q i) f x = (1 - (q i : ℝ)) * partialAt f (.inl i) x -
      (q i : ℝ) * partialAt f (.inr i) x := by
  simp [partial_eq h, D, normal]

lemma rat_R (h : RatPoly f) : RatPoly (R q f) := by
  have ha (i : I) : RatPoly (fun x => avg q x i) := by
    simpa [avg] using ((RatPoly.rational (q i)).mul (RatPoly.left i)).add
      (((RatPoly.rational 1).sub (RatPoly.rational (q i))).mul (RatPoly.right i))
  apply h.sub
  apply poly_sum _ (fixTerm q f)
  intro i
  apply ((RatPoly.left i).sub (RatPoly.right i)).mul
  apply poly_comp _ (proj q) ha ha
  have hd := (Polynomial.partials h).1
  simpa [funext (normal_eq q (poly_smooth h) i)] using
    (((RatPoly.rational 1).sub (RatPoly.rational (q i))).mul (hd (.inl i))).sub
      ((RatPoly.rational (q i)).mul (hd (.inr i)))

lemma proj_normal (i : I) : proj q (normal q i) = 0 := by
  have hw : avg q (normal q i) = 0 := by
    funext j
    by_cases e : j = i <;> simp [avg, normal, axis, e] <;> ring
  exact Prod.ext hw hw

lemma R_line (f : E I → ℝ) (i : I) (w : I → ℝ) (t : ℝ) :
    R q f ((w,w) + t • normal q i) =
    f ((w,w) + t • normal q i) - t * D (normal q i) f (w,w) := by
  have hg (j : I) : gap j ((w,w) + t • normal q i) = if j = i then t else 0 := by
    by_cases e : j = i <;> simp [gap, normal, axis, e] <;> ring
  simp [R, fixTerm, hg, proj_normal, ite_mul]

theorem balanced (h : RatPoly f) (i : I) (w : I → ℝ) :
    (1 - (q i : ℝ)) * partialAt (R q f) (.inl i) (w,w) -
      (q i : ℝ) * partialAt (R q f) (.inr i) (w,w) = 0 := by
  have hs := poly_smooth (rat_R q h)
  rw [← normal_eq q hs]
  have hd := along hs (w,w) (normal q i) 0
  simp only [R_line, zero_smul, add_zero] at hd
  have ht := (along (poly_smooth h) (w,w) (normal q i) 0).sub
    ((hasDerivAt_id' (0 : ℝ)).mul_const (D (normal q i) f (w,w)))
  exact hd.unique (by simpa using ht)

#print axioms rat_R
#print axioms balanced
end Tight.Repair
