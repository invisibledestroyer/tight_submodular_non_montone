import ExecCap
import ExecValue
import Mathlib.Data.Nat.Log

namespace Tight.Exec
open Tight.FiniteLP Tight.Greedy
variable {η : ℚ} {gs : List Mesh} (h : LowerValid η gs) {n : ℕ} {R : Type}

def depth (n : ℕ) := Nat.log 2 ⌈(idealCost h coinRate n:ℚ) / η⌉₊ + 1

lemma depth_spec (n : ℕ) :
    (idealCost h coinRate n:ℝ) ≤ (η:ℝ) * 2^(depth h n) := by
  have he : (idealCost h coinRate n:ℚ) / η ≤ (2:ℚ)^(depth h n) := by
    refine (Nat.le_ceil _).trans ?_
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2)
      ⌈(idealCost h coinRate n:ℚ) / η⌉₊).le
  have ha := (div_le_iff₀ h.1).mp he
  rw [mul_comm]
  simpa only [Rat.cast_mul,Rat.cast_natCast,Rat.cast_pow,Rat.cast_ofNat] using
    (Rat.cast_le (K := ℝ)).mpr ha

def random [Field R] (cmp : R → R → Bool) (n : ℕ) :=
  (ideal h cmp n).cap (depth h n)

theorem fair [Field R] (cmp : R → R → Bool) :
    (random h cmp n).Fair := Prog.cap_fair _ _

variable {M : Mat n} {E : Env (Fin n) ℝ} {cmp : ℝ → ℝ → Bool}
  (ht : ∀ U, E.test U = true ↔ M.ind U)
  (hc : ∀ x y, cmp x y = true ↔ x ≤ y)
  (hf : Compare.Submodular E.value) (hn : ∀ U, 0 ≤ E.value U)
include ht hc hf hn

theorem random_safe (w : Rate) :
    (random h cmp n).Safe E w (idealCost h (w.charge (depth h n)) n) M.ind :=
  Prog.cap_safe (ideal_safe h ht hc hf hn _)

theorem random_calls (hp : 0 < n) :
    ∃ b : ℕ, (random h cmp n).Safe E valueRate b M.ind ∧ (b:ℝ) ≤ (valFactor h:ℝ)*n^5 := by
  refine ⟨idealCost h valueRate n,?_,value_bound h hp⟩
  have hh := random_safe h ht hc hf hn valueRate
  rwa [show valueRate.charge (depth h n) = valueRate by simp [valueRate,Rate.charge]] at hh

theorem random_mean (O : Finset (Fin n)) (ho : M.ind O) (opt : ∀ U, M.ind U → E.value U ≤ E.value O) :
    ((FiniteLP.floor gs:ℝ)-5*η)*E.value O ≤ (random h cmp n).mean E E.value := by
  have hi := ideal_mean h ht hc hf hn O ho opt
  have hm := Prog.cap_mean (depth h n) (ideal_safe h ht hc hf hn coinRate) (hn O)
    (f := E.value) (fun a ha => ⟨hn a,opt a ha⟩)
  have hc' := mul_le_mul_of_nonneg_right (depth_spec h n)
    (div_nonneg (hn O) (show (0:ℝ) ≤ 2^depth h n by positivity))
  rw [mul_assoc,mul_div_cancel₀ _ (by positivity)] at hc'
  unfold random
  linarith only [hi,hm,hc']

theorem random_lower (O : Finset (Fin n)) (ho : M.ind O) (opt : ∀ U, M.ind U → E.value U ≤ E.value O) :
    (lowerValue η gs:ℝ)*E.value O ≤ (random h cmp n).mean E E.value := by
  have hm := random_mean h ht hc hf hn O ho opt
  rw [lowerValue,Rat.cast_max,Rat.cast_zero,Rat.cast_sub,Rat.cast_mul,Rat.cast_ofNat]
  rw [max_mul_of_nonneg _ _ (hn O),zero_mul]
  exact max_le ((random_safe h ht hc hf hn valueRate).range (V := E.value O)
    (f := E.value) (fun a ha => ⟨hn a,opt a ha⟩)).1
    ((mul_le_mul_of_nonneg_right (by linarith only [show (0:ℝ) < η by exact_mod_cast h.1])
      (hn O)).trans hm)

end Tight.Exec
#print axioms Tight.Exec.random_calls
#print axioms Tight.Exec.random_mean
#print axioms Tight.Exec.random_lower
