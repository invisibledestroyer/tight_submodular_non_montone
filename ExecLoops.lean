import ExecOptimize
import MatroidRun

namespace Tight.Exec
open Finset Tight.Greedy Tight.Sampling
variable {I R α : Type} [DecidableEq I]

def alive (E : Env I R) (l : List I) := l.toFinset.filter fun i => E.test {i}

def detect : List I → Prog I R (Finset I)
  | [] => .done ∅
  | i::l => .check {i} fun b =>
    (detect l).bind fun S => .done (if b then insert i S else S)

lemma detect_safe (E : Env I R) (w : Rate) (l : List I) :
    (detect l).Safe E w (l.length*w.test) (· = alive E l) := by
  induction l with
  | nil => simp [detect,Prog.Safe,alive]
  | cons i l ih =>
    rw [detect,Prog.Safe,List.length_cons,Nat.succ_mul,Nat.add_sub_cancel]
    refine ⟨Nat.le_add_left _ _,?_⟩
    apply ih.bind (c := 0)
    rintro S rfl
    simp [Prog.Safe,alive,filter_insert]

def mask (E : Env I R) (S : Finset I) : Env I R := ⟨E.test,fun A => E.value (A ∩ S)⟩

def Prog.masked (S : Finset I) : Prog I R α → Prog I R α
  | .done a => .done a
  | .check A k => .check A (fun r => (k r).masked S)
  | .read A k => .read (A ∩ S) (fun r => (k r).masked S)
  | .toss p k => .toss p (fun r => (k r).masked S)

lemma Prog.masked_mean (E : Env I R) (S : Finset I) (t : Prog I R α) (f : α → ℝ) :
    (t.masked S).mean E f = t.mean (mask E S) f := by
  induction t <;> simp_all only [masked,mean,mask]

lemma Prog.masked_safe (E : Env I R) (S : Finset I) (t : Prog I R α) (w : Rate) (b : ℕ)
    (Q : α → Prop) :
    (t.masked S).Safe E w b Q ↔ t.Safe (mask E S) w b Q := by
  induction t generalizing b <;> simp_all only [masked,Safe,mask]

lemma mask_sub {E : Env I ℝ} (hf : Compare.Submodular E.value) (S : Finset I) :
    Compare.Submodular (mask E S).value := by
  intro A B
  have hu : (A ∪ B) ∩ S = (A ∩ S) ∪ (B ∩ S) := by ext; simp <;> tauto
  have hi : (A ∩ B) ∩ S = (A ∩ S) ∩ (B ∩ S) := by ext; simp <;> tauto
  simpa only [mask,hu,hi] using hf (A ∩ S) (B ∩ S)

variable {n : ℕ} {M : Mat n} {E : Env (Fin n) ℝ} {l : List (Fin n)}
    (ht : ∀ U, E.test U = true ↔ M.ind U) (hl : Full l)

include ht hl in
lemma mask_ind {U : Greedy.Sub n} (hU : M.ind U) :
    (mask E (alive E l)).value U = E.value U := by
  have hs : U ⊆ alive E l := fun i hi => mem_filter.mpr
    ⟨List.mem_toFinset.mpr (hl.2 i),(ht _).mpr (M.down (singleton_subset_iff.mpr hi) hU)⟩
  simp [mask,inter_eq_left.mpr hs]

include ht in
lemma mask_base (l : List (Fin n)) {V : ℝ} (opt : ∀ U, M.ind U → E.value U ≤ V) :
    MatroidRun.baseValue (mask E (alive E l)).value ≤ V := by
  apply sup'_le
  intro U h
  change E.value (U ∩ alive E l) ≤ V
  apply opt
  rcases mem_insert.mp h with rfl | h
  · simpa using M.empty
  obtain ⟨i,_,rfl⟩ := mem_image.mp h
  by_cases hi : i ∈ alive E l
  · rw [inter_eq_left.mpr (singleton_subset_iff.mpr hi)]
    exact (ht _).mp (mem_filter.mp hi).2
  have he : {i} ∩ alive E l = ∅ := by ext j; by_cases hj : j = i <;> simp [hj,hi]
  rw [he]
  exact M.empty

end Tight.Exec
#print axioms Tight.Exec.Prog.masked_safe
#print axioms Tight.Exec.mask_base
