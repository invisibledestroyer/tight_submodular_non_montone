import ExecRandom
import Transcript

namespace Tight.Exec
open MatroidReview.Transcript
variable {I Q : Type}

def treeStep : Tree Q ℝ → Option (Sum Q (Q × (ℝ → Tree Q ℝ)))
  | .done q => some (.inl q)
  | .ask q k => some (.inr (q,k))

lemma tree_path (f : Q → ℝ) (t : Tree Q ℝ) :
    Path treeStep f t (tests f t) (run f t) := by
  induction t with
  | done q => exact .done rfl
  | ask q k ih => exact .ask rfl (ih (f q))

variable (code : Finset I → Q) (test : Finset I → Bool)

/-- Fix the tape and public matroid. The remaining tree asks only value queries. -/
def compile : Prog I ℝ (Finset I) → List Bool → Tree Q ℝ
  | .done U, _ => .done (code U)
  | .check U k, w => compile (k (test U)) w
  | .read U k, w => .ask (code U) (fun x => compile (k x) w)
  | .toss _ k, w => compile (k (w.headD false)) w.tail

variable {test} {code} {t : Prog I ℝ (Finset I)} {P : Finset I → Prop}
    {b : ℕ} {f : Q → ℝ}

theorem compile_path (h : t.Safe ⟨test,f ∘ code⟩ valueRate b P) (w : List Bool) :
    (∃ U, P U ∧ code U = (run f (compile code test t w)).1) ∧
      cost f (compile code test t w) ≤ b := by
  induction t generalizing b w with
  | done U => exact ⟨⟨U,h,rfl⟩,Nat.zero_le _⟩
  | check U k ih =>
    rw [Prog.Safe] at h
    exact ih _ h.2 w
  | read U k ih =>
    rw [Prog.Safe] at h
    obtain ⟨h₁,h₂⟩ := ih _ h.2 w
    rw [compile,run,cost]
    refine ⟨h₁,?_⟩
    change cost f (compile code test (k (f (code U))) w) ≤ b-1 at h₂
    have hb : 1 ≤ b := h.1
    omega
  | toss p k ih =>
    rw [Prog.Safe] at h
    exact ih _ (h.2.2.2 (w.headD false)) w.tail

lemma terminal_value (f : Q → ℝ) (t : Tree Q ℝ) : (run f t).2 = f (run f t).1 := by
  induction t with
  | done => rfl
  | ask q _ ih => exact ih (f q)

end Tight.Exec
#print axioms Tight.Exec.compile_path
#print axioms Tight.Exec.tree_path
