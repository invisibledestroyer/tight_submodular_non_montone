import ExecTree

namespace Tight.Exec
open MatroidReview.Transcript Finset

abbrev Tape (n : ℕ) := Fin n → Bool

lemma tape_sum (n : ℕ) (g : List Bool → ℝ) :
    (∑ w : Tape (n+1), g (List.ofFn w)) =
    (∑ w : Tape n, g (true :: List.ofFn w)) +
    (∑ w : Tape n, g (false :: List.ofFn w)) := by
  let e : Bool × Tape n ≃ Tape (n+1) := Fin.consEquiv (fun _ => Bool)
  have he (a : Bool) (w : Tape n) : List.ofFn (e (a,w)) = a :: List.ofFn w := by
    change List.ofFn (Fin.cons a w : Fin (n+1) → Bool) = _
    rw [List.ofFn_succ]
    simp
  rw [← e.sum_comp (fun w => g (List.ofFn w)),Fintype.sum_prod_type,Fintype.sum_bool]
  simp only [he]

lemma tape_card (n : ℕ) : Fintype.card (Tape n) = 2^n := by
  simp [Tape,Fintype.card_fun]

variable {I Q : Type} {test : Finset I → Bool} {code : Finset I → Q}
    {f : Q → ℝ} {P : Finset I → Prop} {t : Prog I ℝ (Finset I)} {n : ℕ}

theorem compile_sum (hf : t.Fair) (h : t.Safe ⟨test,f ∘ code⟩ coinRate n P) :
    (∑ w : Tape n, (run f (compile code test t (List.ofFn w))).2) =
      2^n * t.mean ⟨test,f ∘ code⟩ (f ∘ code) := by
  induction t generalizing n with
  | done A =>
    simp only [compile,run,Prog.mean,Function.comp_apply,sum_const,card_univ,tape_card,
      nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
  | check A k ih =>
    rw [Prog.Safe] at h
    exact ih _ (hf _) h.2
  | read A k ih =>
    rw [Prog.Safe] at h
    exact ih _ (hf _) h.2
  | toss p k ih =>
    rw [Prog.Safe] at h
    rw [Prog.Fair] at hf
    cases n with
    | zero => exact False.elim (Nat.not_succ_le_zero 0 h.2.2.1)
    | succ n =>
      have he (r) := ih r (hf.2 r) (n := n) (h.2.2.2 r)
      rw [tape_sum n (fun w => (run f (compile code test (.toss p k) w)).2)]
      simp only [compile,List.headD_cons,List.tail_cons,he,Prog.mean,hf.1,Rat.cast_div,
        Rat.cast_one,Rat.cast_ofNat,pow_succ]
      ring

end Tight.Exec
#print axioms Tight.Exec.compile_sum
