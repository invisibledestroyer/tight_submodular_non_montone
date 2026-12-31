import PackRefine
import ExecSelect

namespace Tight.FiniteLP
open Tight.Exec Tight.Packing Tight.Compare Tight.Sampling
variable {I R : Type}

def Mesh.diags (g : Mesh) := (Encodable.sortedUniv g.Diag).filter fun X => decide (g.candidate X)

lemma Mesh.in_diags {g : Mesh} (X : g.Diag) : X ∈ g.diags ↔ g.candidate X := by
  simp [diags,Encodable.mem_sortedUniv]

def Stage.listY (s : Stage) (u : Point I) : List (I → ℚ) :=
  s.g.diags.map fun X e => s.y X (u.x e)

lemma Stage.mem_listY (s : Stage) (u : Point I) (y : I → ℚ) :
    y ∈ s.listY u ↔ ∃ X, s.g.candidate X ∧ (fun e => s.y X (u.x e)) = y := by
  simp [listY,Mesh.in_diags]

namespace LowerValid
variable {η : ℚ} {gs : List Mesh} (h : LowerValid η gs)

def lists (u : Point I) := (List.finRange gs.length).flatMap fun j => (h.pass j).listY u

def countY := ((List.finRange gs.length).map fun j => (h.pass j).g.diags.length).sum

lemma lists_length (u : Point I) : (h.lists u).length = h.countY := by
  simp [lists,countY,List.length_flatMap,List.map_map,Function.comp_def,Stage.listY]

lemma in_lists (u : Point I) (y : I → ℚ) :
    y ∈ h.lists u ↔ ∃ j, y ∈ (h.pass j).listY u := by
  simp [lists]

lemma lists_ok (u : Point I) {y : I → ℚ} (hy : y ∈ h.lists u) :
    ∀ i, 0 ≤ y i ∧ y i ≤ u.x i := by
  obtain ⟨j,hj⟩ := (h.in_lists u y).mp hy
  obtain ⟨X,hX,rfl⟩ := ((h.pass j).mem_listY u y).mp hj
  exact fun i => (h.pass j).feasible_y hX (u.lo i) (u.hi i)

variable [DecidableEq I] {P : Finset I → Prop} {l : List I} {E : Env I R}
  (le : R → R → Bool) (M : Independent P) (ht : ∀ U, E.test U = true ↔ P U) (hl : Full l)
  {f : Finset I → ℝ} (hf : Submodular f) (m : Combo P)

def candidateRun (l : List I) (m : Combo P) :=
  Exec.select le (rounding l m.items) (h.lists m.point)

def candidateCost (w : Rate) (n k : ℕ) :=
  h.countY * ((k+n)*mergeCost w n + (w.value+w.value))

include M ht hl hf in
theorem candidate_safe (w : Rate) :
    (h.candidateRun le l m).Safe E w (h.candidateCost w l.length m.items.length) P := by
  unfold candidateRun candidateCost
  rw [← h.lists_length m.point]
  exact select_safe _ _ M.empty fun _ hy =>
    (round_down M ht hl w hf m (h.lists_ok m.point hy)).1

include M ht hl hf in
theorem candidate_mean [Fintype I] (hn : ∀ U, 0 ≤ f U)
    (hc : ∀ A B, le (E.value A) (E.value B) = true ↔ f A ≤ f B)
    (O : Finset I) (opt : ∀ U, P U → f U ≤ f O) :
    ((floor gs:ℝ)-3*η)*f O ≤ (h.candidateRun le l m).mean E f +
      ∑ i, h.direction m.point l f i * (vertex O i - m.point.real i) := by
  obtain ⟨j,X,hX,hval⟩ := h.average m.point l f O hl hf hn (bounded M ht hl hf opt m)
  let y := fun e => (h.pass j).y X (m.point.x e)
  have hy := (h.in_lists m.point y).mpr ⟨j,((h.pass j).mem_listY m.point y).mpr ⟨X,hX,rfl⟩⟩
  have hall := fun z hz => round_down M ht hl ⟨0,0,0⟩ hf m
    (h.lists_ok m.point (show z ∈ h.lists m.point from hz))
  have hb := select_mean le (rounding l m.items) hc M.empty (fun z hz => (hall z hz).1) hy
  exact hval.trans (add_le_add ((hall y hy).2.trans hb) le_rfl)

end LowerValid
end Tight.FiniteLP
#print axioms Tight.FiniteLP.LowerValid.candidate_safe
#print axioms Tight.FiniteLP.LowerValid.candidate_mean
