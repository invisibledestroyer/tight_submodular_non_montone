import Grid
import Compare
import Mathlib.Logic.Encodable.Pi

/-! 第 3 节的网格和齐次行。每个下标集有限，越界的行用零填充。
    归一化固定一个 H 坐标，不放进齐次行。 -/
namespace Tight.FiniteLP

abbrev Form (V : Type) := V → ℚ

variable {V : Type} [DecidableEq V]

def unit (v : V) : Form V := fun j => if v = j then 1 else 0

variable [Fintype V]

noncomputable def ev (a : Form V) (x : V → ℝ) := ∑ j, (a j : ℝ) * x j

@[simp] lemma ev_unit (v : V) (x : V → ℝ) : ev (unit v) x = x v := by
  simp [ev, unit, apply_ite Rat.cast, ite_mul]

omit [DecidableEq V] in
@[simp] lemma ev_zero (x : V → ℝ) : ev 0 x = 0 := by simp [ev]

omit [DecidableEq V] in
@[simp] lemma ev_sub (a b : Form V) (x : V → ℝ) : ev (a-b) x = ev a x - ev b x := by
  simp [ev, sub_mul, Finset.sum_sub_distrib]

omit [DecidableEq V] in
@[simp] lemma ev_smul (q : ℚ) (a : Form V) (x : V → ℝ) : ev (q • a) x = q * ev a x := by
  simp [ev, Finset.mul_sum, mul_assoc]

omit [DecidableEq V] in
@[simp] lemma ev_neg (a : Form V) (x : V → ℝ) : ev (-a) x = - ev a x := by
  simp [ev, Finset.sum_neg_distrib]

structure Mesh where
  d : ℕ
  p : Fin d → ℚ
  L : ℕ
  m : ℕ
  hd : 1 ≤ d
  hp : ∀ j, 0 < p j ∧ p j < 1
  hL : 2 ≤ L
  hm : 2 ≤ m
  integral : ∀ j, (p j).den ∣ m

namespace Mesh
variable (g : Mesh)

abbrev Axis := Option (Fin g.d × Bool)

def cap : g.Axis → ℕ
  | none => g.L * g.m
  | some _ => g.m

abbrev Node := (i : g.Axis) → Fin (g.cap i + 1)

instance nodeDec : DecidableEq g.Node := Fintype.decidablePiFintype

instance nodeCode : Encodable g.Node :=
  Encodable.ofEquiv _ (Equiv.piEquivSubtypeSigma g.Axis (fun i => Fin (g.cap i + 1)))

def Diagonal (x : g.Node) : Prop := ∀ j : Fin g.d, x (some (j,true)) = x (some (j,false))

instance (x : g.Node) : Decidable (g.Diagonal x) := by unfold Diagonal; infer_instance

abbrev Diag := {x : g.Node // g.Diagonal x}

def candidate (x : g.Diag) : Prop := (x.val none).val ≤ g.m ∧
  ∀ j : Fin g.d, ((x.val (some (j,true))).val : ℚ) ≤ g.m * g.p j

instance (x : g.Diag) : Decidable (g.candidate x) := by unfold candidate; infer_instance

def origin : g.Diag := ⟨fun _ => 0, fun _ => rfl⟩

def corner : g.Node
  | none => 0
  | some (_,true) => Fin.last _
  | some (_,false) => 0

def last : g.Node := fun _ => Fin.last _

def edge (x : g.Node) (i : g.Axis) : Prop := (x i).val < g.cap i
instance (x : g.Node) (i : g.Axis) : Decidable (g.edge x i) := by unfold edge; infer_instance

def step (x : g.Node) (i : g.Axis) : g.Node :=
  Function.update x i ⟨min ((x i).val + 1) (g.cap i), Nat.lt_succ_of_le (min_le_right _ _)⟩

def prev (x : g.Node) (i : g.Axis) : g.Node :=
  Function.update x i ⟨(x i).val - 1, lt_of_le_of_lt (Nat.sub_le _ _) (x i).isLt⟩

abbrev Var := Option ((Bool × g.Node) ⊕ (g.Diag × g.Axis))
abbrev Normal := (Bool × g.Node) ⊕ (Bool × g.Node × g.Axis × g.Axis) ⊕
  (g.Node × g.Axis) ⊕ (g.Diag × g.Axis × Bool) ⊕ g.Diag
abbrev Dense := g.Diag × Fin g.d
abbrev Row := g.Normal ⊕ (g.Dense × Bool) ⊕ g.Diag ⊕ Unit

def obj : g.Var := none
def wit : g.Var := some (.inl (true, g.corner))

def U (a : Bool) (x : g.Node) : Form g.Var := unit (some (.inl (a,x)))
def D (x : g.Node) : Form g.Var := g.U true x - g.U false x
def s (x : g.Diag) (i : g.Axis) : Form g.Var := unit (some (.inr (x,i)))
def slope (a : Bool) (x : g.Node) (i : g.Axis) : Form g.Var :=
  (g.m : ℚ) • (g.U a (g.step x i) - g.U a x)

def normal : g.Normal → Form g.Var
  | .inl (a,x) => g.U a x
  | .inr (.inl (a,x,i,j)) =>
    if g.edge x i ∧ g.edge x j ∧ g.edge (g.step x j) i then
      g.slope a x i - g.slope a (g.step x j) i else 0
  | .inr (.inr (.inl (x,i))) => if g.edge x i then g.D x - g.D (g.step x i) else 0
  | .inr (.inr (.inr (.inl (x,i,true)))) =>
    if g.edge x.val i then g.s x i - g.slope false x.val i else 0
  | .inr (.inr (.inr (.inl (x,i,false)))) =>
    if 0 < (x.val i).val then g.slope false (g.prev x.val i) i - g.s x i else 0
  | .inr (.inr (.inr (.inr x))) =>
    if g.candidate x then unit g.obj - g.U false x.val else 0

def bal (j : g.Dense) : Form g.Var :=
  (1 - g.p j.2) • g.s j.1 (some (j.2,true)) - g.p j.2 • g.s j.1 (some (j.2,false))

def row : g.Row → Form g.Var
  | .inl n => g.normal n
  | .inr (.inl (j,true)) => g.bal j
  | .inr (.inl (j,false)) => -g.bal j
  | .inr (.inr (.inl x)) => g.s x none - g.D x.val
  | .inr (.inr (.inr _)) => g.D g.last

def Feas (y : g.Var → ℝ) : Prop := y g.wit = 1 ∧ ∀ r, 0 ≤ ev (g.row r) y

lemma candidate_zero : g.candidate g.origin := by
  refine ⟨Nat.zero_le _, fun j => ?_⟩
  change ((0:ℕ):ℚ) ≤ _
  rw [Nat.cast_zero]
  exact mul_nonneg (Nat.cast_nonneg _) (g.hp j).1.le

lemma priority {y : g.Var → ℝ} (h : ∀ r, 0 ≤ ev (g.row r) y) : 0 ≤ y g.obj := by
  have h₁ := h (.inl (.inl (false,g.origin.val)))
  have h₂ := h (.inl (.inr (.inr (.inr (.inr g.origin)))))
  simp only [row, normal, candidate_zero, if_true, ev_sub, ev_unit] at h₁ h₂
  exact h₁.trans (sub_nonneg.mp h₂)

def ones : g.Var → ℚ
  | some (.inr _) => 0
  | _ => 1

lemma initial : g.Feas (fun i => (g.ones i : ℝ)) := by
  refine ⟨by simp [wit,ones], ?_⟩
  rintro (n | (⟨j,_ | _⟩ | x | u))
  · rcases n with ⟨a,x⟩ | ⟨a,x,i,j⟩ | ⟨x,i⟩ | ⟨x,i,_ | _⟩ | x <;>
      simp [row,normal,slope,D,U,s,ones,obj] <;>
      split <;> simp
  all_goals simp [row,bal,D,U,s,ones]

end Mesh
end Tight.FiniteLP

#print axioms Tight.FiniteLP.Mesh.initial
#print axioms Tight.FiniteLP.Mesh.priority
