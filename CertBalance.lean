import CertExpr

namespace Tight.Search.Expr
open Tight.Certificate Tight.Hardness Tight.Repair Set
variable {I : Type}

def addAll : (n : ℕ) → (Fin n → Expr I) → Expr I
  | 0,_ => lit 0
  | n+1,f => plus (f 0) (addAll n (fun j => f j.succ))

lemma addAll_sem (n : ℕ) (f : Fin n → Expr I) (x : Pair I) :
    (addAll n f).sem x = ∑ i, (f i).sem x := by
  induction n with
  | zero => simp [addAll,sem]
  | succ n ih => simp only [addAll,sem,ih,Fin.sum_univ_succ]

def meanExpr (q : I → ℚ) (i : I) : Expr I :=
  plus (times (lit (q i)) (left i)) (times (lit (1-q i)) (right i))

def atMean (q : I → ℚ) : Expr I → Expr I
  | lit r => lit r
  | left i | right i => meanExpr q i
  | plus p r => plus (atMean q p) (atMean q r)
  | minus p r => minus (atMean q p) (atMean q r)
  | times p r => times (atMean q p) (atMean q r)

lemma atMean_sem (q : I → ℚ) (p : Expr I) (x : Pair I) :
    (atMean q p).sem x = p.sem (avg q x,avg q x) := by
  induction p <;> simp_all [atMean,meanExpr,sem,avg]

variable {n : ℕ}

def fixExpr (q : Fin n → ℚ) (p : Expr (Fin n)) (i : Fin n) :=
  times (minus (left i) (right i)) (atMean q
    (minus (times (lit (1-q i)) (diff (.inl i) p)) (times (lit (q i)) (diff (.inr i) p))))

def repair (q : Fin n → ℚ) (p : Expr (Fin n)) :=
  minus p (addAll n (fixExpr q p))

lemma repair_sem (q : Fin n → ℚ) (p : Expr (Fin n)) : (repair q p).sem = R q p.sem := by
  funext x
  simp only [repair,sem,addAll_sem,R]
  apply congrArg (p.sem x - ·)
  apply Finset.sum_congr rfl
  intro i _
  rw [fixTerm,normal_eq q p.smooth]
  simp only [fixExpr,sem,atMean_sem,diff_spec,Rat.cast_sub,Rat.cast_one,gap]
  rfl

lemma balance_all (q : Fin n → ℚ) (p : Expr (Fin n)) (i : Fin n) (w : Fin n → ℝ) :
    (1-(q i:ℝ))*partialAt (repair q p).sem (.inl i) (w,w) -
      (q i:ℝ)*partialAt (repair q p).sem (.inr i) (w,w) = 0 := by
  rw [repair_sem]
  exact balanced q p.rational i w

variable [Fintype I] [DecidableEq I]

lemma strict_fixed (J : Strict I) : EqOn (R J.q J.J) J.J (cube I) := by
  have hg : Good J.q := fun i => by exact_mod_cast J.density i
  intro x hx
  have hp := proj_mem hg hx
  have hw : avg J.q x ∈ Icc (0 : I → ℝ) 1 := ⟨hp.1.1,hp.2.1⟩
  have hz (i : I) : D (normal J.q i) J.J (proj J.q x) = 0 := by
    rw [normal_eq J.q (poly_smooth J.rational)]
    exact J.balance i _ hw
  simp only [R,fixTerm,hz,mul_zero,Finset.sum_const_zero,sub_zero]

lemma partial_congr {f h : Pair I → ℝ} (hf : Smooth f) (hh : Smooth h)
    (he : EqOn f h (cube I)) (i : I ⊕ I) : EqOn (partialAt f i) (partialAt h i) (cube I) := by
  intro x hx
  have hu := cube_diff x hx
  rw [partial_eq hf,partial_eq hh]
  unfold D
  rw [← (hf.differentiable (by simp) x).fderivWithin hu,
      ← (hh.differentiable (by simp) x).fderivWithin hu,fderivWithin_congr' he hx]

lemma strict_hessian (J : Strict I) (i j : I ⊕ I) (x : Pair I) (hx : x ∈ cube I) :
    partialAt (partialAt (R J.q J.J) i) j x < 0 := by
  have hr := rat_R J.q J.rational
  have he := partial_congr (poly_smooth hr) (poly_smooth J.rational) (strict_fixed J) i
  have he' := partial_congr (poly_smooth ((Polynomial.partials hr).1 i))
    (poly_smooth ((Polynomial.partials J.rational).1 i)) he j
  rw [he' hx]
  exact J.hessian i j x hx

end Tight.Search.Expr
#print axioms Tight.Search.Expr.balance_all
#print axioms Tight.Search.Expr.strict_hessian
