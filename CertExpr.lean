import LiftScore
import Mathlib.Tactic.DeriveEncodable
import Mathlib.Data.Rat.Encodable

/-! Finite syntax for Definition 1. Only the real semantics and its proofs are
noncomputable. All evaluation and differentiation on input data are rational. -/
namespace Tight.Search
open Certificate Hardness Repair

inductive Expr (I : Type) where
  | lit (r : ℚ)
  | left (i : I)
  | right (i : I)
  | plus (p q : Expr I)
  | minus (p q : Expr I)
  | times (p q : Expr I)
  deriving Encodable

abbrev QPair (I : Type) := (I → ℚ) × (I → ℚ)
variable {I : Type}

noncomputable def realPair (x : QPair I) : Pair I :=
  (fun i => (x.1 i:ℝ), fun i => (x.2 i:ℝ))

namespace Expr

def eval : Expr I → QPair I → ℚ
  | lit r, _ => r
  | left i, x => x.1 i
  | right i, x => x.2 i
  | plus p q, x => p.eval x + q.eval x
  | minus p q, x => p.eval x - q.eval x
  | times p q, x => p.eval x * q.eval x

noncomputable def sem : Expr I → Pair I → ℝ
  | lit r => fun _ => (r:ℝ)
  | left i => fun x => x.1 i
  | right i => fun x => x.2 i
  | plus p q => fun x => p.sem x + q.sem x
  | minus p q => fun x => p.sem x - q.sem x
  | times p q => fun x => p.sem x * q.sem x

lemma eval_cast (p : Expr I) (x : QPair I) : (p.eval x:ℝ) = p.sem (realPair x) := by
  induction p <;> simp_all [sem,eval,realPair]

lemma rational (p : Expr I) : RatPoly p.sem := by
  induction p with
  | lit r => exact .rational r
  | left i => exact .left i
  | right i => exact .right i
  | plus _ _ a b => exact .add a b
  | minus _ _ a b => exact .sub a b
  | times _ _ a b => exact .mul a b

lemma represent {F : Pair I → ℝ} (hf : RatPoly F) : ∃ p : Expr I, p.sem = F := by
  induction hf with
  | rational r => exact ⟨lit r,rfl⟩
  | left i => exact ⟨left i,rfl⟩
  | right i => exact ⟨right i,rfl⟩
  | add _ _ a b =>
    obtain ⟨p,rfl⟩ := a
    obtain ⟨q,rfl⟩ := b
    exact ⟨plus p q,rfl⟩
  | sub _ _ a b =>
    obtain ⟨p,rfl⟩ := a
    obtain ⟨q,rfl⟩ := b
    exact ⟨minus p q,rfl⟩
  | mul _ _ a b =>
    obtain ⟨p,rfl⟩ := a
    obtain ⟨q,rfl⟩ := b
    exact ⟨times p q,rfl⟩

variable [DecidableEq I]

def diff (i : I ⊕ I) : Expr I → Expr I
  | lit _ => lit 0
  | left j => lit (if Sum.inl j = i then 1 else 0)
  | right j => lit (if Sum.inr j = i then 1 else 0)
  | plus p q => plus (diff i p) (diff i q)
  | minus p q => minus (diff i p) (diff i q)
  | times p q => plus (times (diff i p) q) (times p (diff i q))

variable [Fintype I]

lemma smooth (p : Expr I) : Smooth p.sem := poly_smooth p.rational

lemma diff_spec (i : I ⊕ I) (p : Expr I) : (diff i p).sem = partialAt p.sem i := by
  rw [partial_eq p.smooth]
  induction p with
  | lit r => simp [diff,sem,dconst]
  | left j =>
    rw [← partial_eq (smooth (left j))]
    funext x
    have h := ((hasDerivAt_id' (0:ℝ)).mul_const ((axis i).1 j)).const_add (x.1 j)
    have hh : partialAt (left j).sem i x = (axis i).1 j := by
      simpa only [one_mul] using h.deriv
    rw [hh]
    cases i <;> simp [diff,sem,axis,apply_ite Rat.cast]
  | right j =>
    rw [← partial_eq (smooth (right j))]
    funext x
    have h := ((hasDerivAt_id' (0:ℝ)).mul_const ((axis i).2 j)).const_add (x.2 j)
    have hh : partialAt (right j).sem i x = (axis i).2 j := by
      simpa only [one_mul] using h.deriv
    rw [hh]
    cases i <;> simp [diff,sem,axis,apply_ite Rat.cast]
  | plus p q a b => rw [diff,sem,sem,a,b,dadd p.smooth q.smooth]
  | minus p q a b => rw [diff,sem,sem,a,b,dsub p.smooth q.smooth]
  | times p q a b => simp only [diff,sem,a,b,dmul p.smooth q.smooth]

end Expr
end Tight.Search
#print axioms Tight.Search.Expr.diff_spec
#print axioms Tight.Search.Expr.represent
