import ExecMean
import ProductGrad

namespace Tight.Exec
open Tight.Sampling
variable {I R : Type} [DecidableEq I]

def sample (z : I → ℚ) : List I → Prog I R (Finset I)
  | [] => .done ∅
  | i::l => (sample z l).bind fun U => .toss (z i) fun r =>
      .done (if r then insert i U else U)

def difference [Sub R] (A B : Finset I) : Prog I R R :=
  .read A fun a => .read B fun b => .done (a-b)

def marginal [Sub R] (z : I → ℚ) (l : List I) (i : I) : Prog I R R :=
  (sample z l).bind fun U => difference (insert i (U.erase i)) (U.erase i)

def increment [Sub R] (z y : I → ℚ) (l : List I) : Prog I R R :=
  (sample z l).bind fun U => (sample y l).bind fun V => difference U V

variable (l : List I) (z y : I → ℚ)

lemma sample_mean (E : Env I R) (f : Finset I → ℝ) :
    (sample z l).mean E f = draw l (fun i => z i) f := by
  induction l generalizing f with
  | nil => rfl
  | cons i l ih =>
    rw [sample,Prog.mean_bind,ih,draw]
    apply congrArg (draw l _)
    funext U
    simp [Prog.mean,trial,add_comm]

lemma sample_safe (E : Env I R) (w : Rate) (hz : ProbVec (fun i => z i)) :
    (sample z l).Safe E w (l.length*w.coin) (fun _ => True) := by
  induction l with
  | nil => trivial
  | cons i l ih =>
    rw [sample,List.length_cons,Nat.succ_mul]
    apply ih.bind
    intro U _
    rw [Prog.Safe]
    have hh := hz i
    dsimp only at hh
    exact ⟨by exact_mod_cast hh.1,by exact_mod_cast hh.2,le_rfl,fun _ => trivial⟩

variable (E : Env I ℝ)
lemma marginal_mean (i : I) (hl : Full l) :
    (marginal z l i).mean E id = partialValue l E.value (fun e => z e) i := by
  rw [marginal,Prog.mean_bind,sample_mean,← draw_gain hl.1 (hl.2 i)]
  rfl

lemma increment_mean :
    (increment z y l).mean E id =
      draw l (fun i => z i) E.value - draw l (fun i => y i) E.value := by
  have h (a : ℝ) (b : Finset I → ℝ) (v : I → ℝ) :
      draw l v (fun U => a - b U) = a - draw l v b := by
    simpa only [one_mul,neg_one_mul,← sub_eq_add_neg,draw_const] using
      draw_linear (l := l) (z := v) (f := fun _ => a) (g := b) 1 (-1)
  simp only [increment,Prog.mean_bind,sample_mean,difference,Prog.mean,id_eq]
  simp_rw [h]
  simpa only [one_mul,neg_one_mul,← sub_eq_add_neg,draw_const] using
    draw_linear (l := l) (z := fun i => z i) (f := E.value)
      (g := fun _ => draw l (fun i => y i) E.value) 1 (-1)

variable (w : Rate) {B : ℝ} (hb : ∀ U, 0 ≤ E.value U ∧ E.value U ≤ B)
include hb
lemma difference_safe (A C : Finset I) :
    (difference A C).Safe E w (w.value+w.value) (fun x => |x| ≤ B) := by
  rw [difference,Prog.Safe,Prog.Safe,Nat.add_sub_cancel_left,Prog.Safe]
  exact ⟨Nat.le_add_right _ _,le_rfl,payoff_difference hb A C⟩

lemma marginal_safe (i : I) (hz : ProbVec (fun i => z i)) :
    (marginal z l i).Safe E w (l.length*w.coin + (w.value+w.value)) (fun x => |x| ≤ B) :=
  (sample_safe l z E w hz).bind (fun _ _ => difference_safe E w hb _ _)

lemma increment_safe (hz : ProbVec (fun i => z i)) (hy : ProbVec (fun i => y i)) :
    (increment z y l).Safe E w (l.length*w.coin + (l.length*w.coin + (w.value+w.value)))
      (fun x => |x| ≤ B) :=
  (sample_safe l z E w hz).bind (fun _ _ =>
    (sample_safe l y E w hy).bind (fun _ _ => difference_safe E w hb _ _))

end Tight.Exec
#print axioms Tight.Exec.marginal_mean
#print axioms Tight.Exec.increment_mean
#print axioms Tight.Exec.increment_safe
