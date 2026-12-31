import ExecSample
import Mathlib.Logic.Equiv.Finset

namespace Tight.Exec.Prog
open Finset
variable {I R J α : Type}

def scale [SMul ℚ R] (q : ℚ) (t : Prog I R R) :=
  t.bind fun a => .done (q • a)

def plus [Add R] (t u : Prog I R R) :=
  t.bind fun a => u.bind fun b => .done (a+b)

def accumulate [Add R] [Zero R] (t : J → Prog I R R) : List J → Prog I R R
  | [] => .done 0
  | j::l => (t j).plus (accumulate t l)

def sumAll [Add R] [Zero R] [Fintype J] [Encodable J] (t : J → Prog I R R) :=
  accumulate t (Encodable.sortedUniv J)

variable (E : Env I ℝ)

lemma mean_add (t : Prog I ℝ α) (f g : α → ℝ) :
    t.mean E (fun i => f i + g i) = t.mean E f + t.mean E g := by
  induction t <;> simp_all only [mean] <;> ring

lemma mean_mul (t : Prog I ℝ α) (r : ℝ) (f : α → ℝ) :
    t.mean E (fun i => r * f i) = r * t.mean E f := by
  induction t <;> simp_all only [mean] <;> ring

lemma mean_scale (t : Prog I ℝ ℝ) (q : ℚ) :
    (scale q t).mean E id = (q:ℝ) * t.mean E id := by
  rw [scale,mean_bind]
  simp only [mean,id_eq,Rat.smul_def]
  exact mean_mul E t q id

lemma mean_plus (t u : Prog I ℝ ℝ) :
    (t.plus u).mean E id = t.mean E id + u.mean E id := by
  simp only [plus,mean_bind,mean,id_eq]
  have he (a : ℝ) : u.mean E (fun b => a+b) = a + u.mean E id := by
    simpa only [id_eq,mean_const] using mean_add E u (fun _ => a) id
  simp_rw [he]
  simpa only [id_eq,mean_const] using mean_add E t id (fun _ => u.mean E id)

lemma mean_sumAll [Fintype J] [Encodable J] (t : J → Prog I ℝ ℝ) :
    (sumAll t).mean E id = ∑ j, (t j).mean E id := by
  classical
  have h (l : List J) (hl : l.Nodup) :
      (accumulate t l).mean E id = ∑ j ∈ l.toFinset, (t j).mean E id := by
    induction l with
    | nil => simp [accumulate,mean]
    | cons j l ih =>
      rw [accumulate,mean_plus,ih (List.nodup_cons.mp hl).2,List.toFinset_cons,
        sum_insert (by simpa using (List.nodup_cons.mp hl).1)]
  simpa [sumAll] using h _ (Encodable.sortedUniv_nodup J)

variable {E} {w : Rate} {t u : Prog I ℝ ℝ} {b c : ℕ} {K L : ℝ}

lemma safe_scale (q : ℚ) (h : t.Safe E w b (fun a => |a| ≤ K)) :
    (scale q t).Safe E w b (fun a => |a| ≤ |(q:ℝ)| * K) := by
  exact h.bind (c := 0) (fun a ha => by
    rw [Safe,Rat.smul_def,abs_mul]
    exact mul_le_mul_of_nonneg_left ha (abs_nonneg _))

lemma safe_plus (h : t.Safe E w b (fun a => |a| ≤ K)) (h' : u.Safe E w c (fun a => |a| ≤ L)) :
    (t.plus u).Safe E w (b+c) (fun a => |a| ≤ K+L) :=
  h.bind fun a ha => h'.bind (c := 0) fun d hd => (abs_add_le a d).trans (add_le_add ha hd)

lemma safe_sumAll [Fintype J] [Encodable J] {v : J → Prog I ℝ ℝ} {B : J → ℝ}
    (h : ∀ j, (v j).Safe E w b (fun a => |a| ≤ B j)) :
    (sumAll v).Safe E w (Fintype.card J*b) (fun a => |a| ≤ ∑ j, B j) := by
  classical
  have ha (l : List J) (hl : l.Nodup) :
      (accumulate v l).Safe E w (l.length*b) (fun a => |a| ≤ ∑ j ∈ l.toFinset, B j) := by
    induction l with
    | nil => simp [accumulate,Safe]
    | cons j l ih =>
      rw [accumulate,List.length_cons,Nat.succ_mul,Nat.add_comm,List.toFinset_cons,
        sum_insert (by simpa using (List.nodup_cons.mp hl).1)]
      exact safe_plus (h j) (ih (List.nodup_cons.mp hl).2)
  simpa [sumAll] using ha _ (Encodable.sortedUniv_nodup J)

end Tight.Exec.Prog
#print axioms Tight.Exec.Prog.safe_sumAll
#print axioms Tight.Exec.Prog.mean_sumAll
