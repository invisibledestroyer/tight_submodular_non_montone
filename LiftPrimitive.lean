import LiftBounds
import Mathlib.Analysis.Calculus.Deriv.Pow

noncomputable section
namespace Tight.Repair
set_option linter.unusedSectionVars false
open Certificate Hardness Set
open scoped ContDiff
variable {I : Type} [Fintype I] [DecidableEq I]
variable {f g : E I → ℝ}

def coord (i : A I) (x : E I) := Hessian.coord x i

lemma rat_coord (i : A I) : RatPoly (coord i) := by
  cases i with
  | inl i => exact RatPoly.left i
  | inr i => exact RatPoly.right i

lemma caxis (i j : A I) : coord i (axis j) = if i = j then 1 else 0 :=
  Polynomial.coord_axis j i

lemma cadd (i : A I) (x y : E I) : coord i (x+y) = coord i x + coord i y := by
  cases i <;> rfl
lemma csub (i : A I) (x y : E I) : coord i (x-y) = coord i x - coord i y := by
  cases i <;> rfl
lemma csmul (i : A I) (t : ℝ) (x : E I) : coord i (t • x) = t * coord i x := by
  cases i <;> rfl

lemma dcoord (i : A I) (v : E I) : D v (coord i) = fun _ => coord i v := by
  funext x
  have h := along (poly_smooth (rat_coord i)) x v 0
  rw [zero_smul,add_zero] at h
  simp_rw [cadd, csmul] at h
  exact h.unique (by simpa using ((hasDerivAt_id' (0:ℝ)).mul_const (coord i v)).const_add (coord i x))

lemma rat_pow (h : RatPoly f) (n : ℕ) : RatPoly (fun x => f x ^ n) := by
  induction n with
  | zero => simpa using (RatPoly.rational (I := I) 1)
  | succ n ih => simpa only [pow_succ] using ih.mul h

lemma dpower (i : A I) (n : ℕ) :
    D (axis i) (fun x => coord i x ^ (n+1)) = fun x => ((n:ℝ)+1) * coord i x ^ n := by
  funext x
  have h := along (poly_smooth (rat_pow (rat_coord i) (n+1))) x (axis i) 0
  rw [zero_smul,add_zero] at h
  simp only [cadd,csmul,caxis,if_true,mul_one] at h
  apply h.unique
  simpa using (((hasDerivAt_id' (0:ℝ)).const_add (coord i x)).pow (n+1))

/-- Group monomials by the power of a single coordinate. -/
inductive Pieces (i : A I) : (E I → ℝ) → Prop
  | term (c : E I → ℝ) (n : ℕ) (hc : RatPoly c) (dc : D (axis i) c = fun _ => 0) :
      Pieces i (fun x => c x * coord i x ^ n)
  | add {u v} : Pieces i u → Pieces i v → Pieces i (fun x => u x + v x)
  | sub {u v} : Pieces i u → Pieces i v → Pieces i (fun x => u x - v x)

variable {i : A I}

lemma Pieces.mul (h : Pieces i f) (k : Pieces i g) : Pieces i (fun x => f x * g x) := by
  induction h with
  | add _ _ a b => simpa only [add_mul] using a.add b
  | sub _ _ a b => simpa only [sub_mul] using a.sub b
  | term c n hc dc =>
    induction k with
    | add _ _ a b => simpa only [mul_add] using a.add b
    | sub _ _ a b => simpa only [mul_sub] using a.sub b
    | term e m he de =>
      have dz : D (axis i) (fun x => c x * e x) = fun _ => 0 := by
        rw [dmul (poly_smooth hc) (poly_smooth he),dc,de]
        simp
      have hh := Pieces.term (i := i) _ (n+m) (hc.mul he) dz
      convert hh using 1
      funext x
      rw [pow_add]
      ring

lemma coord_pieces (i j : A I) : Pieces i (coord j) := by
  by_cases h : j = i
  · subst j
    have ho : RatPoly (I := I) (fun _ => 1) := by simpa using (RatPoly.rational (I := I) 1)
    simpa using Pieces.term (i := i) _ 1 ho (dconst _ _)
  · have hz : D (axis i) (coord j) = fun _ => 0 := by rw [dcoord,caxis,if_neg h]
    simpa using Pieces.term (i := i) _ 0 (rat_coord j) hz

lemma pieces (i : A I) (hf : RatPoly f) : Pieces i f := by
  induction hf with
  | rational q => simpa using Pieces.term (i := i) _ 0 (RatPoly.rational q) (dconst _ _)
  | left j => exact coord_pieces i (.inl j)
  | right j => exact coord_pieces i (.inr j)
  | add _ _ h k => exact h.add k
  | sub _ _ h k => exact h.sub k
  | mul _ _ h k => exact h.mul k

theorem primitive (i : A I) (hf : RatPoly f) :
    ∃ P : E I → ℝ, RatPoly P ∧ D (axis i) P = f := by
  have h := pieces i hf
  clear hf
  induction h with
  | add _ _ a b =>
    obtain ⟨P,hP,dP⟩ := a
    obtain ⟨Q,hQ,dQ⟩ := b
    exact ⟨_,hP.add hQ, by rw [dadd (poly_smooth hP) (poly_smooth hQ),dP,dQ]⟩
  | sub _ _ a b =>
    obtain ⟨P,hP,dP⟩ := a
    obtain ⟨Q,hQ,dQ⟩ := b
    exact ⟨_,hP.sub hQ, by rw [dsub (poly_smooth hP) (poly_smooth hQ),dP,dQ]⟩
  | term c n hc dc =>
    have ht : RatPoly (I := I) (fun _ => ((n:ℝ)+1)⁻¹) := by
      have he : ((n:ℝ)+1)⁻¹ = ((((n:ℚ)+1)⁻¹ : ℚ) : ℝ) := by
        rw [Rat.cast_inv,Rat.cast_add,Rat.cast_natCast,Rat.cast_one]
      rw [he]; exact RatPoly.rational _
    have hk := rat_pow (rat_coord i) (n+1)
    refine ⟨_, ht.mul (hc.mul hk), ?_⟩
    rw [dscale (poly_smooth (hc.mul hk)),dmul (poly_smooth hc) (poly_smooth hk), dc, dpower]
    funext x
    simp only [zero_mul, zero_add]
    field_simp

def face (i : A I) : E I →L[ℝ] E I :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x => x - coord i x • axis i
    map_add' := by intros; rw [cadd,add_smul]; abel
    map_smul' := by intros; rw [csmul,mul_smul, RingHom.id_apply,smul_sub] }

lemma face_eq (i : A I) (x : E I) : face i x = x - coord i x • axis i := rfl

lemma face_axis (i j : A I) : face i (axis j) = if i = j then 0 else axis j := by
  by_cases h : i = j <;> simp [face_eq,caxis,h]

lemma face_face (i : A I) (x : E I) : face i (face i x) = face i x := by
  simp [face_eq,csub,csmul,caxis]

lemma rat_face (i : A I) (hf : RatPoly f) : RatPoly (fun x => f (face i x)) := by
  have h (j : A I) : RatPoly (fun x => coord j (face i x)) := by
    simp only [face_eq,csub,csmul,caxis]
    have k : RatPoly (I := I) (fun _ => if j = i then 1 else 0) := by
      by_cases e : j = i
      · simpa [e] using RatPoly.rational (I := I) 1
      · simpa [e] using RatPoly.rational (I := I) 0
    exact (rat_coord j).sub ((rat_coord i).mul k)
  exact poly_comp hf (face i) (fun j => h (.inl j)) (fun j => h (.inr j))

theorem prescribe (i : A I) (hf : RatPoly f) (hg : RatPoly g) :
    ∃ P : E I → ℝ, RatPoly P ∧ D (axis i) P = f ∧ ∀ x, P (face i x) = g (face i x) := by
  obtain ⟨S,hS,dS⟩ := primitive i hf
  refine ⟨_,hS.add (rat_face i (hg.sub hS)),?_,?_⟩
  · rw [dadd (poly_smooth hS) (poly_smooth (rat_face i (hg.sub hS))),dS,
      dcomp (poly_smooth (hg.sub hS)),face_axis]
    funext x; simp [D]
  · intro x
    simp [face_face]

#print axioms prescribe
end Tight.Repair
