import GridDGradient
import KernelJump
import Mathlib.MeasureTheory.Function.Floor

/-! 对角参数的阶梯斜率，含平移的精确恒等式和可测性。 -/
noncomputable section
namespace Tight.FiniteLP.Mesh
open MeasureTheory
variable {g : Mesh}

def dup (u : g.Shared) : g.Space := fun i => u (i.map Prod.fst)

lemma paired_dup (u : g.Shared) : Paired (dup u) := fun _ => rfl

def dnode (u : g.Shared) : g.Diag := ⟨baseNode (dup u),paired_base (paired_dup u)⟩

lemma dnode_measurable (g : Mesh) : Measurable (dnode (g := g)) := by
  apply Measurable.subtype_mk
  apply measurable_pi_lambda
  intro i
  let f : ℕ → Fin (g.cap i + 1) := fun n =>
    ⟨min n (g.cap i - 1),Nat.lt_succ_of_le ((min_le_right _ _).trans (Nat.sub_le _ _))⟩
  have h : Measurable (fun u : g.Shared => (g.m:ℝ)*u (i.map Prod.fst)) :=
    measurable_const.mul (measurable_pi_apply (i.map Prod.fst))
  exact (measurable_of_countable f).comp h.nat_floor

def S (y : g.Var → ℝ) (i : g.Axis) (v u : g.Shared) := ev (g.s (dnode (v+u)) i) y

lemma S_measurable (y : g.Var → ℝ) (i : g.Axis) (v : g.Shared) : Measurable (S y i v) :=
  (measurable_of_finite (fun w : g.Diag => ev (g.s w i) y)).comp
    ((dnode_measurable g).comp (measurable_const.add measurable_id))

def shiftAll (g : Mesh) (ℓ : ℝ) : g.Shared := fun _ => ℓ

lemma S_translate (y : g.Var → ℝ) (i : g.Axis) (v u : g.Shared) (ℓ : ℝ) :
    S y i v (u + g.shiftAll ℓ) =
    ev (g.s (indexAt (dup (v+u)) (paired_dup _) ℓ) i) y := by
  have he : dnode (v + (u + g.shiftAll ℓ)) = indexAt (dup (v+u)) (paired_dup _) ℓ := by
    apply Subtype.ext
    change baseNode (dup (v + (u + g.shiftAll ℓ))) = baseNode (translate (dup (v+u)) ℓ)
    congr 1
    funext j
    simp [dup,translate,shiftAll,add_assoc]
  rw [S,he]

lemma S_jump (y : g.Var → ℝ) (i : g.Axis) (v u : g.Shared) (ℓ : ℝ) :
    Kernel.jump (S y i v) (g.shiftAll ℓ) u =
    gap y (indexAt (dup (v+u)) (paired_dup _) (-ℓ))
      (indexAt (dup (v+u)) (paired_dup _) ℓ) i := by
  have he : u - g.shiftAll ℓ = u + g.shiftAll (-ℓ) := by
    ext j
    simp [shiftAll,sub_eq_add_neg]
  rw [Kernel.jump,he,S_translate,S_translate,gap]

def centerOf (η : ℝ) (x : g.Space) (θ : Stretch) : g.Shared
  | none => θ () * x none
  | some j => (1-2*η)*x (some (j,true))

lemma centerOf_eq {x : g.Space} (hx : Paired x) (η : ℝ) (θ : Stretch) (u : g.Shared) :
    dup (centerOf η x θ + u) = addShared (scaled η x θ) u := by
  ext i
  rcases i with _ | ⟨j,_ | _⟩
  · rfl
  · simp [dup,centerOf,addShared,scaled,hx j]
  rfl

end Tight.FiniteLP.Mesh
#print axioms Tight.FiniteLP.Mesh.S_measurable
#print axioms Tight.FiniteLP.Mesh.S_jump
