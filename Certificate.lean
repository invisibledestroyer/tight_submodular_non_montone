import Barrier
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

/-! Definition 1 of the manuscript. Rational polynomials are described by
    an inductive grammar on functions. A maximum is witnessed explicitly. -/
noncomputable section
namespace Tight.Certificate
open Hardness Set
variable {I : Type}

inductive RatPoly : (Pair I → ℝ) → Prop where
  | rational (q : ℚ) : RatPoly (fun _ => (q:ℝ))
  | left (i : I) : RatPoly (fun x => x.1 i)
  | right (i : I) : RatPoly (fun x => x.2 i)
  | add {f g} : RatPoly f → RatPoly g → RatPoly (fun x => f x + g x)
  | sub {f g} : RatPoly f → RatPoly g → RatPoly (fun x => f x - g x)
  | mul {f g} : RatPoly f → RatPoly g → RatPoly (fun x => f x * g x)

def axis [DecidableEq I] : I ⊕ I → Pair I
  | .inl i => (fun j => if j = i then 1 else 0, 0)
  | .inr i => (0, fun j => if j = i then 1 else 0)

def partialAt [DecidableEq I] (f : Pair I → ℝ) (i : I ⊕ I) (x : Pair I) : ℝ :=
  deriv (fun t : ℝ => f (x + t • axis i)) 0

structure Strict (I : Type) [DecidableEq I] where
  q : I → ℚ
  J : Pair I → ℝ
  rational : RatPoly J
  density : ∀ i, 0 < q i ∧ q i < 1
  pos : ∀ x ∈ Icc (0 : Pair I) 1, 0 < J x
  hessian : ∀ i j x, x ∈ Icc (0 : Pair I) 1 → partialAt (partialAt J i) j x < 0
  balance : ∀ i w, w ∈ Icc (0 : I → ℝ) 1 →
    (1-(q i:ℝ))*partialAt J (.inl i) (w,w) -
      (q i:ℝ)*partialAt J (.inr i) (w,w) = 0

def scores : Set ℝ :=
  {r | ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (_ : DecidableEq I)
    (F : Strict I) (M : ℝ), IsGreatest
      {v | ∃ w : I → ℝ, (∀ i, 0 ≤ w i ∧ w i ≤ F.q i) ∧ F.J (w,w) = v} M ∧
      M / F.J (1,0) = r}

def C := sInf scores

/-- A strict rational example of score one, for nonemptiness. -/
def simple (x : Pair Unit) : ℝ := 5 - (2 - (x.1 () + x.2 ()))^2

lemma axis_sum (x : Pair Unit) (i : Unit ⊕ Unit) (t : ℝ) :
    (x + t • axis i).1 () + (x + t • axis i).2 () = x.1 () + x.2 () + t := by
  cases i <;> simp [axis] <;> ring

lemma simple_partial (i : Unit ⊕ Unit) :
    partialAt simple i = fun x => 2 * (2 - (x.1 () + x.2 ())) := by
  funext x
  unfold partialAt simple
  simp_rw [axis_sum]
  have h := ((hasDerivAt_id' (0:ℝ)).const_add (x.1 () + x.2 ())).const_sub 2
  simp_rw [pow_two]
  exact ((h.mul h).const_sub 5).deriv.trans (by ring)

def exampleCert : Strict Unit where
  q := fun _ => 1/2
  J := simple
  density := fun _ => by norm_num
  rational := by
    have r := (RatPoly.rational 2).sub ((RatPoly.left ()).add (RatPoly.right ()))
    unfold simple
    simp_rw [pow_two]
    simpa using (RatPoly.rational 5).sub (r.mul r)
  pos := by
    intro x hx
    have ha : 0 ≤ x.1 () := hx.1.1 ()
    have hb : 0 ≤ x.2 () := hx.1.2 ()
    have hc : x.1 () ≤ 1 := hx.2.1 ()
    have hd : x.2 () ≤ 1 := hx.2.2 ()
    unfold simple
    nlinarith [mul_nonneg (add_nonneg ha hb)
      (show 0 ≤ 4 - (x.1 () + x.2 ()) by linarith)]
  hessian := by
    intro i j x _
    rw [simple_partial]
    unfold partialAt
    simp_rw [axis_sum]
    have h := ((hasDerivAt_id' (0:ℝ)).const_add (x.1 () + x.2 ())).const_sub 2
    rw [(h.const_mul 2).deriv]
    norm_num
  balance := by
    intro i w _
    rw [simple_partial,simple_partial]
    push_cast
    ring

theorem one_mem : (1:ℝ) ∈ scores := by
  refine ⟨Unit,inferInstance,inferInstance,inferInstance,exampleCert,4,⟨?_,?_⟩,?_⟩
  · exact ⟨fun _ => 1/2,fun _ => by norm_num [exampleCert],by norm_num [exampleCert,simple]⟩
  · rintro _ ⟨w,hw,rfl⟩
    have h := (hw ()).2
    norm_num [exampleCert,simple] at h ⊢
    nlinarith [sq_nonneg (w () - 1/2)]
  · norm_num [exampleCert,simple]

theorem nonnegative : (0:ℝ) ∈ lowerBounds scores := by
  rintro _ ⟨I,fi,ni,de,F,_,hm,rfl⟩
  have h0 := F.pos (0,0) ⟨le_rfl,⟨zero_le_one,zero_le_one⟩⟩
  have h1 := F.pos (1,0) ⟨⟨zero_le_one,le_rfl⟩,⟨le_rfl,zero_le_one⟩⟩
  exact div_nonneg (h0.le.trans (hm.2 ⟨0,fun i =>
    ⟨le_rfl,by change (0:ℝ) ≤ (F.q i:ℝ); exact_mod_cast (F.density i).1.le⟩,rfl⟩)) h1.le

theorem glb : IsGLB scores C := isGLB_csInf ⟨1,one_mem⟩ ⟨0,nonnegative⟩

theorem le_one : C ≤ 1 := glb.1 one_mem

theorem flat_le (h : Flatten scores) : flatThreshold ≤ C := by
  by_contra! hc
  obtain ⟨r,hr,hl⟩ := Grid.below glb hc
  obtain ⟨s,hs,hs'⟩ := h r hr _ hl
  exact (flat_glb.1 hs).not_gt hs'

theorem pos (h : Flatten scores) : 0 < C :=
  lt_of_lt_of_le (Real.exp_pos (-1)) (flat_bracket.1.trans (flat_le h))

theorem query_bound (h : Flatten scores) {c : ℝ} (hc : C < c) :
    Obstructs c ∧ c ∉ poly := Hardness.upper glb h hc

end Tight.Certificate
