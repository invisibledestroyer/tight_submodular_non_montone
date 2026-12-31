import ProductInc
import PassBias

/-! Expected product values on a grid with nonnegative, constant increments. -/
noncomputable section
namespace Tight.FiniteLP
open Tight.Sampling Tight.Compare Finset
variable {I : Type} {g : Mesh}

structure ProductMap (g : Mesh) (I : Type) where
  prob : g.Node → I → ℝ
  add : I → ℝ
  coeff : g.Axis → I → ℝ
  raw : ∀ X, ProbVec (prob X)
  moved : ∀ X, ProbVec (prob X + add)
  pos : ∀ e, 0 ≤ add e
  nn : ∀ i e, 0 ≤ coeff i e
  jump : ∀ X i, g.edge X i → ∀ e,
    prob (g.step X i) e - prob X e = g.h * coeff i e

namespace ProductMap
variable (P : ProductMap g I) {X : g.Node} {i : g.Axis}

def arg (b : Bool) (X : g.Node) := if b then P.prob X + P.add else P.prob X

lemma range (b : Bool) (X : g.Node) : ProbVec (P.arg b X) := by
  cases b
  · exact P.raw X
  exact P.moved X

lemma arg_inc (b : Bool) (h : g.edge X i) (e : I) :
    P.arg b (g.step X i) e - P.arg b X e = g.h * P.coeff i e := by
  cases b
  · exact P.jump X i h e
  simp only [arg,if_true,Pi.add_apply,add_sub_add_right_eq_sub]
  exact P.jump X i h e

lemma step_up (b : Bool) (h : g.edge X i) : P.arg b X ≤ P.arg b (g.step X i) :=
  fun e => sub_nonneg.mp ((P.arg_inc b h e).symm ▸ mul_nonneg g.h_pos.le (P.nn i e))

lemma arg_up (X : g.Node) : P.arg false X ≤ P.arg true X :=
  fun e => le_add_of_nonneg_right (P.pos e)

variable [DecidableEq I] (l : List I) (f : Finset I → ℝ)

def val (b : Bool) (X : g.Node) := draw l (P.arg b X) f

variable {l f}

lemma val_DR [Fintype I] (hl : Full l) (hf : Submodular f) (b : Bool) {j : g.Axis}
    (hi : g.edge X i) (hj : g.edge X j) (he : g.edge (g.step X j) i) :
    P.val l f b (g.step (g.step X j) i) - P.val l f b (g.step X j) ≤
      P.val l f b (g.step X i) - P.val l f b X := by
  have h (e) : P.arg b (g.step (g.step X j) i) e - P.arg b (g.step X j) e =
      P.arg b (g.step X i) e - P.arg b X e :=
    (P.arg_inc b he e).trans (P.arg_inc b hi e).symm
  have hu : P.arg b (g.step X i) ≤ P.arg b (g.step (g.step X j) i) := by
    intro e
    linarith only [h e,P.step_up b hj e]
  exact draw_DR hl hf (P.range _ _) (P.range _ _) (P.range _ _) (P.range _ _)
    (P.step_up b hi) (P.step_up b hj) hu h

lemma diff_down [Fintype I] (hl : Full l) (hf : Submodular f) (hi : g.edge X i) :
    P.val l f true (g.step X i) - P.val l f false (g.step X i) ≤
      P.val l f true X - P.val l f false X := by
  apply draw_DR hl hf (P.range false _) (P.range true _) (P.range false _) (P.range true _)
    (P.arg_up X) (P.step_up false hi) (P.step_up true hi)
  intro e
  simp [arg]

variable [Fintype I]
def slopeAt (l : List I) (f : Finset I → ℝ) (X : g.Node) (i : g.Axis) :=
  ∑ e, P.coeff i e * partialValue l f (P.prob X) e

lemma sandwich (hl : Full l) (hf : Submodular f) (hi : g.edge X i) :
    P.slopeAt l f (g.step X i) i ≤ g.m*(P.val l f false (g.step X i)-P.val l f false X) ∧
      g.m*(P.val l f false (g.step X i)-P.val l f false X) ≤ P.slopeAt l f X i := by
  have h := draw_tangent hl hf (P.raw X) (P.raw (g.step X i)) (P.step_up false hi)
  have he (u : I → ℝ) : (g.m:ℝ) * (∑ e,
      (P.prob (g.step X i) e - P.prob X e)*u e) = ∑ e, P.coeff i e * u e := by
    rw [mul_sum]
    apply sum_congr rfl
    intro e _
    rw [P.jump X i hi,← mul_assoc,← mul_assoc,Mesh.h,mul_one_div_cancel g.mpos.ne',one_mul]
  have ha := mul_le_mul_of_nonneg_left h.1 g.mpos.le
  have hb := mul_le_mul_of_nonneg_left h.2 g.mpos.le
  rw [he] at ha hb
  exact ⟨ha,hb⟩

lemma upper_tangent (hl : Full l) (hf : Submodular f) (X : g.Node) :
    P.val l f true X - P.val l f false X ≤
      ∑ e, P.add e * partialValue l f (P.prob X) e := by
  have h := (draw_tangent hl hf (P.raw X) (P.moved X) (P.arg_up X)).2
  simp only [Pi.add_apply,add_sub_cancel_left] at h
  exact h

end ProductMap
end Tight.FiniteLP
#print axioms Tight.FiniteLP.ProductMap.val_DR
#print axioms Tight.FiniteLP.ProductMap.sandwich
