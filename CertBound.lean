import CertExpr

namespace Tight.Search
open Hardness Repair

variable {I : Type} {x y : Pair I} {δ : ℝ}

def Near (x y : Pair I) (δ : ℝ) :=
  (∀ i, |x.1 i - y.1 i| ≤ δ) ∧ (∀ i, |x.2 i - y.2 i| ≤ δ)

namespace Expr

/-- Simultaneous sup bound and Lipschitz bound. No coefficient expansion needed. -/
def cost : Expr I → ℚ
  | lit r => |r|
  | left _ | right _ => 1
  | plus p q | minus p q => p.cost + q.cost
  | times p q => 2 * p.cost * q.cost

lemma cost_nn (p : Expr I) : 0 ≤ p.cost := by
  induction p <;> simp only [cost] <;> positivity

lemma sup (p : Expr I) (hx : x ∈ cube I) : |p.sem x| ≤ (p.cost:ℝ) := by
  induction p with
  | lit r => simp [cost,sem]
  | left i =>
    change |x.1 i| ≤ ((1:ℚ):ℝ)
    rw [Rat.cast_one,abs_of_nonneg (hx.1.1 i)]
    exact hx.2.1 i
  | right i =>
    change |x.2 i| ≤ ((1:ℚ):ℝ)
    rw [Rat.cast_one,abs_of_nonneg (hx.1.2 i)]
    exact hx.2.2 i
  | plus p q a b =>
    simp only [sem,cost,Rat.cast_add]
    exact (abs_add_le _ _).trans (add_le_add a b)
  | minus p q a b =>
    simp only [sem,cost,Rat.cast_add]
    exact (abs_sub _ _).trans (add_le_add a b)
  | times p q a b =>
    simp only [sem,cost,Rat.cast_mul,Rat.cast_ofNat,abs_mul]
    have hh := (abs_nonneg _).trans a
    exact mul_le_mul (a.trans (by linarith only [hh] : (p.cost:ℝ) ≤ 2*p.cost)) b
      (abs_nonneg _) (by linarith only [hh])

lemma lip (p : Expr I) (hx : x ∈ cube I) (hy : y ∈ cube I)
    (hδ : 0 ≤ δ) (hxy : Near x y δ) : |p.sem x - p.sem y| ≤ (p.cost:ℝ)*δ := by
  induction p with
  | lit r =>
    simp only [sem,cost,sub_self,abs_zero,Rat.cast_abs]
    exact mul_nonneg (abs_nonneg _) hδ
  | left i => simpa [sem,cost] using hxy.1 i
  | right i => simpa [sem,cost] using hxy.2 i
  | plus p q a b =>
    simp only [sem,cost,Rat.cast_add,add_mul]
    rw [add_sub_add_comm]
    exact (abs_add_le _ _).trans (add_le_add a b)
  | minus p q a b =>
    simp only [sem,cost,Rat.cast_add,add_mul]
    rw [sub_sub_sub_comm]
    exact (abs_sub _ _).trans (add_le_add a b)
  | times p q a b =>
    simp only [sem,cost,Rat.cast_mul,Rat.cast_ofNat]
    have h₁ := mul_le_mul (p.sup hx) b (abs_nonneg _) ((abs_nonneg _).trans (p.sup hx))
    have h₂ := mul_le_mul a (q.sup hy) (abs_nonneg _) ((abs_nonneg _).trans a)
    rw [show p.sem x*q.sem x - p.sem y*q.sem y =
      p.sem x*(q.sem x-q.sem y)+(p.sem x-p.sem y)*q.sem y by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    linarith only [h₁,h₂]

end Expr
end Tight.Search
#print axioms Tight.Search.Expr.lip
