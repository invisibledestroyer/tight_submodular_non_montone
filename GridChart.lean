import GridCompact
import Lift

noncomputable section
namespace Tight.FiniteLP.Mesh
open Tight.Lift Tight.Balance Tight.Saturation
open scoped ContDiff
variable (g : Mesh)

def addPair (q : ℚ) : ListQ g.d := Fin.cons q g.p

@[simp] lemma q_zero (q : ℚ) : Lift.rates (g.addPair q) 0 = (q:ℝ) := by
  simp [Lift.rates,addPair]

@[simp] lemma q_succ (q : ℚ) (i : Fin g.d) :
    Lift.rates (g.addPair q) i.succ = (g.p i:ℝ) := by simp [Lift.rates,addPair]

lemma pair_valid {q : ℚ} (hq : (0:ℝ) < q) (hq' : (q:ℝ) < 1) :
    valid (g.addPair q) := by
  intro i
  cases i using Fin.cases with
  | zero => rw [q_zero]; exact ⟨hq,hq'⟩
  | succ i => rw [q_succ]; exact_mod_cast g.hp i

lemma pair_floor (q : ℚ) {μ : ℝ} (hμ : μ ≤ g.minRate) (i : Index g.d) (hi : i ≠ 0) :
    μ ≤ Lift.rates (g.addPair q) i ∧ μ ≤ 1 - Lift.rates (g.addPair q) i := by
  cases i using Fin.cases with
  | zero => contradiction
  | succ j =>
    rw [q_succ]
    exact ⟨hμ.trans (g.minRate_le j).1,hμ.trans (g.minRate_le j).2⟩

def rest (x : X g.d) : g.Space
  | none => (x 0).2
  | some (j,true) => (x j.succ).1
  | some (j,false) => (x j.succ).2

def offset (q : ℝ) (w : W g.d) : g.Shared
  | none => (1-q)*w 0
  | some j => w j.succ

lemma rest_smooth : ContDiff ℝ ∞ g.rest := by
  apply contDiff_pi.mpr
  rintro (_ | ⟨j,_|_⟩)
  · exact contDiff_snd.comp (contDiff_apply ℝ (ℝ × ℝ) 0)
  · exact contDiff_snd.comp (contDiff_apply ℝ (ℝ × ℝ) j.succ)
  · exact contDiff_fst.comp (contDiff_apply ℝ (ℝ × ℝ) j.succ)

lemma rest_witness : g.rest (witness g.d) = loc g.corner := by
  funext i
  rcases i with _ | ⟨j,_|_⟩ <;> simp [rest,witness,loc,corner,cap,g.mpos.ne']

lemma rest_box {p : ListQ g.d} {x : X g.d} (hx : box p x) : extended (g.rest x) := by
  refine ⟨(hx 0).2.2.1,?_⟩
  intro j b
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hx j.succ
  rw [if_neg j.succ_ne_zero] at h₄
  cases b
  · exact ⟨h₃,h₄⟩
  exact ⟨h₁,h₂⟩

lemma rest_diagonal (q : ℚ) (w : W g.d) :
    g.rest (T (g.addPair q) w) = dup (g.offset q w) := by
  funext i
  rcases i with _ | ⟨j,_|_⟩ <;>
    simp [rest,T,diagonal,Lift.sparse,dup,offset]

lemma rest_feasible {q : ℚ} (hq : (0:ℝ) < q) (hq' : (q:ℝ) < 1)
    {w : W g.d} (hw : feasible (g.addPair q) w) : g.diagOK (g.offset q w) := by
  have hw₀ : w 0 ≤ 1 := by simpa using (hw 0).2
  have hv := (hw 0).1
  refine ⟨mul_nonneg (sub_nonneg.mpr hq'.le) hv,
    (mul_le_of_le_one_left hv (sub_le_self 1 hq.le)).trans hw₀,?_⟩
  intro j
  simpa [offset] using hw j.succ

def oldAxis : g.Axis → Lift.Axis g.d
  | none => (0,false)
  | some (j,b) => (j.succ,b)

lemma cases_axis (i : Lift.Axis g.d) : i = (0,true) ∨ ∃ j, i = g.oldAxis j := by
  rcases i with ⟨i,b⟩
  cases i using Fin.cases with
  | zero =>
    cases b
    · exact .inr ⟨none,rfl⟩
    exact .inl rfl
  | succ j => exact .inr ⟨some (j,b),rfl⟩

lemma rest_move (x : X g.d) (i : g.Axis) (t : ℝ) :
    g.rest (x + t • unitVec (g.oldAxis i)) = g.rest x + t • stepVec i := by
  funext j
  rcases i with _ | ⟨k,_|_⟩ <;> rcases j with _ | ⟨l,_|_⟩ <;>
    simp [rest,oldAxis,unitVec,stepVec,Pi.single_apply,apply_ite Prod.fst,apply_ite Prod.snd,
      eq_comm]

lemma rest_fixed (x : X g.d) (t : ℝ) :
    g.rest (x+t • unitVec (0,true)) = g.rest x := by
  funext j
  rcases j with _|⟨k,_|_⟩ <;> simp [rest,unitVec]

lemma a_fixed (x : X g.d) (i : g.Axis) (t : ℝ) :
    ((x+t • unitVec (g.oldAxis i)) 0).1 = (x 0).1 := by
  rcases i with _ | ⟨k,b⟩ <;> simp [oldAxis,unitVec,eq_comm]

lemma a_move (x : X g.d) (t : ℝ) :
    ((x+t • unitVec (d := g.d) (0,true)) 0).1 = (x 0).1 + t := by simp [unitVec]

end Tight.FiniteLP.Mesh
#print axioms Tight.FiniteLP.Mesh.rest_move
#print axioms Tight.FiniteLP.Mesh.rest_feasible
