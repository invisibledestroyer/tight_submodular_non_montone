import GridElim

/-! 从齐次行计算有理最优赋值与全部行乘子。
    只保留目标列 t 和归一化列 w。 -/
namespace Tight.FiniteLP.FM
variable {R V : Type} [Fintype R] [Fintype V] [DecidableEq R] [DecidableEq V]
  [Encodable R] [Encodable V] (A : R → Form V)

def start (R : Type) [Fintype R] [Encodable R] [DecidableEq R] : List (Form R) :=
  (Encodable.sortedUniv R).map unit

def dropCols (t w : V) : List V :=
  (Encodable.sortedUniv V).filter fun i => decide (i ≠ t ∧ i ≠ w)

def plane (t w : V) := elim A (dropCols t w) (start R)

lemma start_nonneg : ∀ u ∈ start R, ∀ r, 0 ≤ u r := by
  intro u hu
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hu
  intro r
  unfold unit
  split <;> norm_num

omit [DecidableEq R] [DecidableEq V] [Encodable R] [Encodable V] in
lemma ev_val (u : Form R) (x : Form V) :
    ev (col A u) (fun i => (x i : ℝ)) = (val A x u : ℝ) := by
  simp [ev,val]

omit [DecidableEq V] [Encodable V] in
lemma start_iff (x : Form V) :
    Sat A (start R) x ↔ ∀ r, 0 ≤ ev (A r) (fun j => (x j : ℝ)) := by
  have hc (r : R) : col A (unit r) = A r := by
    funext i
    simp [col,unit,ite_mul]
  constructor
  · intro h r
    have z := h (unit r) (by simp [start])
    simpa only [hc] using (show (0:ℝ) ≤ ev (col A (unit r)) (fun j => (x j : ℝ)) by
      rw [ev_val]; exact_mod_cast z)
  · intro h u hu
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp hu
    have z := h r
    rw [← hc, ev_val] at z
    exact_mod_cast z

variable (t w : V) (x : Form V)

structure Base : Prop where
  diff : t ≠ w
  one : x w = 1
  cost : x t = 1
  feas : ∀ r, 0 ≤ ev (A r) (fun j => (x j : ℝ))
  floor : ∀ y, (∀ r, 0 ≤ ev (A r) y) → 0 ≤ y t

def pivot : Form R := (lower A t (plane A t w) x).getD 0
def solution : Form V :=
  back A (dropCols t w) (start R) (shift x t (raiseBy A t (plane A t w) x))
def dual : Form R := fun r => pivot A t w x r / col A (pivot A t w x) t

namespace Base
variable {A t w x} (b : Base A t w x)
include b

lemma on_plane : Sat A (plane A t w) x :=
  elim_sat A ((start_iff A x).mpr b.feas) _

lemma chosen : lower A t (plane A t w) x = some (pivot A t w x) := by
  unfold pivot
  cases e : lower A t (plane A t w) x with
  | some u => rfl
  | none =>
    have h : Sat A (plane A t w) (shift x t (-2)) := by
      intro u hu
      have hn : col A u t ≤ 0 := by
        by_contra! hp
        have hm : u ∈ pos A t (plane A t w) := by simp [pos,hu,hp]
        rw [List.argmax_eq_none.mp e] at hm
        contradiction
      rw [val_shift]
      exact add_nonneg (b.on_plane u hu) (mul_nonneg_of_nonpos_of_nonpos (by norm_num) hn)
    obtain ⟨hs,he⟩ := back_spec A (is := dropCols t w) (s := start R) h
    have ht := b.floor _ ((start_iff A _).mp hs)
    rw [he t (by simp [dropCols])] at ht
    norm_num [shift,b.cost] at ht

lemma pivot_spec : pivot A t w x ∈ plane A t w ∧ 0 < col A (pivot A t w x) t := by
  have hm : pivot A t w x ∈ pos A t (plane A t w) := List.argmax_mem b.chosen
  simpa [pos] using hm

lemma recovered : Sat A (start R) (solution A t w x) ∧
    solution A t w x w = 1 ∧
    solution A t w x t = 1 + bound A t x (pivot A t w x) := by
  have hs : Sat A (plane A t w) (shift x t (raiseBy A t (plane A t w) x)) := by
    intro u hu
    rw [val_shift]
    exact raise_spec A (project_sat A b.on_plane t) hu
  obtain ⟨h,he⟩ := back_spec A (is := dropCols t w) (s := start R) hs
  refine ⟨h, ?_, ?_⟩
  · unfold solution
    rw [he w (by simp [dropCols])]
    simp [shift,b.diff,b.one]
  · unfold solution
    rw [he t (by simp [dropCols])]
    simp [shift,raiseBy,b.chosen,b.cost]

lemma dual_nonneg (r : R) : 0 ≤ dual A t w x r :=
  div_nonneg ((certificate A start_nonneg b.pivot_spec.1).1 r) b.pivot_spec.2.le

lemma pivot_eval (y : V → ℝ) : ev (col A (pivot A t w x)) y =
    (col A (pivot A t w x) t : ℝ) * y t + (col A (pivot A t w x) w : ℝ) * y w := by
  have hz := (certificate A start_nonneg b.pivot_spec.1).2.1
  unfold ev
  rw [← Finset.sum_subset (Finset.subset_univ ({t,w} : Finset V))]
  · simp [b.diff]
  intro i _ hi
  have h : i ∈ dropCols t w := by simpa [dropCols] using hi
  rw [hz _ h]
  simp

lemma dual_identity (y : V → ℝ) :
    y t - (solution A t w x t : ℝ) * y w = ∑ r, (dual A t w x r : ℝ) * ev (A r) y := by
  let u := pivot A t w x
  have hp : (col A u t : ℝ) ≠ 0 := by exact_mod_cast b.pivot_spec.2.ne'
  have hx : (val A x u : ℝ) = (col A u t : ℝ) + col A u w := by
    rw [← ev_val]
    simpa [b.one,b.cost,u] using b.pivot_eval (fun i => (x i : ℝ))
  have he : (∑ r, (dual A t w x r : ℝ) * ev (A r) y) =
      ev (col A u) y / col A u t := by
    change (∑ r, ((u r / col A u t : ℚ) : ℝ) * ev (A r) y) = _
    simp only [Rat.cast_div, div_mul_eq_mul_div]
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
    congr 1
    simp only [ev,col,Rat.cast_sum,Rat.cast_mul,Finset.sum_mul,Finset.mul_sum,mul_assoc]
    rw [Finset.sum_comm]
  rw [he,b.recovered.2.2,bound,Rat.cast_add,Rat.cast_one,Rat.cast_div,Rat.cast_neg,hx,b.pivot_eval y]
  change y t - (1 + -((col A u t : ℝ) + col A u w) / col A u t) * y w =
      ((col A u t : ℝ) * y t + (col A u w : ℝ) * y w) / col A u t
  field_simp
  ring

lemma optimal {y : V → ℝ} (hw : y w = 1) (hy : ∀ r, 0 ≤ ev (A r) y) :
    (solution A t w x t : ℝ) ≤ y t := by
  have hh : 0 ≤ ∑ r, (dual A t w x r : ℝ) * ev (A r) y :=
    Finset.sum_nonneg fun r _ => mul_nonneg (by exact_mod_cast b.dual_nonneg r) (hy r)
  rw [← b.dual_identity y, hw, mul_one] at hh
  exact sub_nonneg.mp hh

end Base
end Tight.FiniteLP.FM

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 800000
namespace Tight.FiniteLP.Mesh
variable (g : Mesh)

instance diagDec : DecidableEq g.Diag := inferInstanceAs (DecidableEq {x : g.Node // g.Diagonal x})
instance normalDec : DecidableEq g.Normal := by unfold Normal; infer_instance
instance denseDec : DecidableEq g.Dense := by unfold Dense; infer_instance
instance rowDec : DecidableEq g.Row := by unfold Row; infer_instance
instance normalFin : Fintype g.Normal := by unfold Normal; infer_instance
instance rowFin : Fintype g.Row := by unfold Row; infer_instance
instance rowEnc : Encodable g.Row := by unfold Row; infer_instance
instance varEnc : Encodable g.Var := by unfold Var; infer_instance

def opt := FM.solution g.row g.obj g.wit g.ones
def alpha : ℚ := g.opt g.obj
def mult := FM.dual g.row g.obj g.wit g.ones

lemma base : FM.Base g.row g.obj g.wit g.ones :=
  ⟨by simp [obj,wit],rfl,rfl,g.initial.2,fun _ h => g.priority h⟩

lemma opt_feas : g.Feas (fun i => (g.opt i : ℝ)) := by
  exact ⟨by change (g.opt g.wit : ℝ) = 1; rw [show g.opt g.wit = 1 from g.base.recovered.2.1,Rat.cast_one],(FM.start_iff _ _).mp g.base.recovered.1⟩

lemma optimal {y : g.Var → ℝ} (h : g.Feas y) : (g.alpha : ℝ) ≤ y g.obj :=
  g.base.optimal h.1 h.2

lemma alpha_bounds : 0 ≤ g.alpha ∧ g.alpha ≤ 1 := by
  refine ⟨by exact_mod_cast g.priority g.opt_feas.2, ?_⟩
  have h := g.optimal g.initial
  change (g.alpha : ℝ) ≤ ((1:ℚ):ℝ) at h
  exact_mod_cast h

lemma mult_nonneg (r : g.Row) : 0 ≤ g.mult r := g.base.dual_nonneg r

lemma identity (y : g.Var → ℝ) :
    y g.obj - (g.alpha : ℝ) * y g.wit = ∑ r, (g.mult r : ℝ) * ev (g.row r) y :=
  g.base.dual_identity y

end Tight.FiniteLP.Mesh
#print axioms Tight.FiniteLP.Mesh.opt_feas
#print axioms Tight.FiniteLP.Mesh.optimal
#print axioms Tight.FiniteLP.Mesh.identity
#print axioms Tight.FiniteLP.Mesh.alpha_bounds
