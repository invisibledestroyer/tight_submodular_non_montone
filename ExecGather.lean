import ExecSum

namespace Tight.Exec.Prog
variable {I R : Type} [DecidableEq I]

def gather [Zero R] (v : I → Prog I R R) : List I → Prog I R (I → R)
  | [] => .done 0
  | i::l => (v i).bind fun x => (gather v l).bind fun y => .done (Function.update y i x)

variable {v : I → Prog I ℝ ℝ} {E : Env I ℝ} {w : Rate} {b : ℕ} {B : ℝ}

lemma gather_safe (hB : 0 ≤ B) (h : ∀ i, (v i).Safe E w b (fun x => |x| ≤ B))
    (l : List I) :
    (gather v l).Safe E w (l.length*b) (fun y => ∀ i, |y i| ≤ B) := by
  induction l with
  | nil =>
    rw [gather,Safe]
    simpa using (show ∀ _i : I, 0 ≤ B from fun _ => hB)
  | cons i l ih =>
    rw [gather,List.length_cons,Nat.succ_mul,Nat.add_comm]
    apply (h i).bind
    intro x hx
    apply ih.bind (c := 0)
    intro y hy
    rw [Safe]
    intro e
    by_cases he : e = i
    · subst e
      simpa using hx
    simpa [he] using hy e

lemma gather_mean {l : List I} {i : I} (hi : i ∈ l) :
    (gather v l).mean E (fun y => y i) = (v i).mean E id := by
  induction l with
  | nil => contradiction
  | cons j l ih =>
    by_cases h : i = j
    · subst j
      simp only [gather,mean_bind,mean,Function.update_self,mean_const]
      rfl
    have hi' := (List.mem_cons.mp hi).resolve_left h
    simp only [gather,mean_bind,mean,Function.update_of_ne h,mean_const,ih hi']

omit [DecidableEq I] in
lemma mean_sum {α J : Type} [Fintype J] (t : Prog I ℝ α) (g : J → α → ℝ) :
    t.mean E (fun x => ∑ i, g i x) = ∑ i, t.mean E (g i) := by
  induction t with
  | done => rfl
  | check _ _ ih | read _ _ ih => simp only [mean,ih]
  | toss _ _ ih => simp only [mean,ih,Finset.mul_sum,Finset.sum_add_distrib]

lemma gather_pairing [Fintype I] {l : List I} (hl : Tight.Sampling.Full l) (w : I → ℝ) :
    (gather v l).mean E (fun y => ∑ i, y i * w i) = ∑ i, (v i).mean E id * w i := by
  rw [mean_sum (gather v l) (fun i y => y i * w i)]
  apply Finset.sum_congr rfl
  intro i _
  simp only [mul_comm _ (w i)]
  rw [mean_mul E (gather v l) (w i) (fun y => y i),gather_mean (hl.2 i)]

end Tight.Exec.Prog
#print axioms Tight.Exec.Prog.gather_pairing
#print axioms Tight.Exec.Prog.gather_safe
