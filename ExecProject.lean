import ExecGreedy
import PackMove

namespace Tight.Exec
open Tight.Packing Tight.Outer Tight.Sampling Tight.Greedy
variable {n : ℕ} {R : Type}

section Source
variable [Field R] (le : R → R → Bool) (l : List (Fin n)) (z : Fin n → R)

def weights (L : Mixture (Fin n)) (i : Fin n) : R := z i - (coord L i : R)

def payment (L : Mixture (Fin n)) (A : Finset (Fin n)) :=
  ∑ i, weights z L i * ((if i ∈ A then (1:R) else 0) - (coord L i:R))

def improve (d : ℚ) : ℕ → Mixture (Fin n) → Prog (Fin n) R (Mixture (Fin n))
  | 0, L => .done L
  | k+1, L => (greedy le l (weights z L)).bind fun A =>
      if le (payment z L A) ((n:R)*d) then .done L else improve d k (move d L A)

def step (s : ℕ) : ℚ := (1/(s:ℚ))^2/2

def projectRun (s : ℕ) (x : Mixture (Fin n)) (u : Fin n → R) :=
  improve le l (fun i => (coord x i:R) + (1/(s:R))*u i) (step s) (4*s^2) x

end Source

variable {M : Mat n} {E : Env (Fin n) ℝ} {l : List (Fin n)} {le : ℝ → ℝ → Bool}
  (ht : ∀ U, E.test U = true ↔ M.ind U)
  (hc : ∀ x y, le x y = true ↔ x ≤ y) (hl : Full l)

lemma payment_eq (z : Vec n) (L : Mixture (Fin n)) (A : Finset (Fin n)) :
    payment z L A = gap (z-vector L) (Greedy.vertex A) (vector L) := rfl

def GoodMix (M : Mat n) (b : ℕ) (x : Vec n) (L : Mixture (Fin n)) :=
  Valid M.ind L ∧ total L = 1 ∧ L.length ≤ b ∧ vector L = x

include ht hc hl
lemma improve_safe (w : Rate) (z : Vec n) {d : ℚ} (hd : 0 < d) (hu : d < 1)
    (k : ℕ) {L : Mixture (Fin n)} (h : Valid M.ind L) (hL : total L = 1) :
    (improve le l z d k L).Safe E w (k*(l.length*w.test))
      (GoodMix M (L.length+k) (loop (Exec.region M le l hc hl) z d k (vector L))) := by
  induction k generalizing L with
  | zero => exact ⟨h,hL,le_rfl,rfl⟩
  | succ k ih =>
    rw [improve,loop,Nat.succ_mul,Nat.add_comm (k * _)]
    apply (greedy_safe M le l E ht w (weights z L)).bind
    rintro A rfl
    let U := greedyOut M le l (weights z L)
    have hv : M.ind U := (greedy_opt M le l hc hl _ ∅ M.empty).1
    change Prog.Safe E w (if le (payment z L U) _ then _ else _) _
      (GoodMix M _ (if gap (z-vector L) (Greedy.vertex U) (vector L) ≤ _ then _ else _))
    rw [payment_eq]
    by_cases he : gap (z-vector L) (Greedy.vertex U) (vector L) ≤ (n:ℝ)*d
    · rw [if_pos ((hc _ _).mpr he),if_pos he,Prog.Safe]
      exact ⟨h,hL,Nat.le_add_right _ _,rfl⟩
    rw [if_neg (mt (hc _ _).mp he),if_neg he]
    obtain ⟨h₁,h₂⟩ := move_ok hd hu h hL hv
    have hw := ih h₁ h₂
    rw [move_length,move_vector,show L.length+1+k = L.length+(k+1) by omega] at hw
    exact hw

theorem project_safe (w : Rate) {s : ℕ} (hs : 0 < s)
    {L : Mixture (Fin n)} (h : Valid M.ind L) (hL : total L = 1) (u : Vec n) :
    (projectRun le l s L u).Safe E w ((4*s^2)*(l.length*w.test))
      (GoodMix M (L.length+4*s^2) (project (Exec.region M le l hc hl) s (vector L) u)) := by
  have hs' : (1:ℚ) ≤ s := by exact_mod_cast hs
  have h1 : 1/(s:ℚ) ≤ 1 := one_div_le_one_div_of_le zero_lt_one hs' |>.trans (by simp)
  have hd : 0 < step s := by unfold step; positivity
  have hu : step s < 1 := by
    unfold step
    have h2 : (1/(s:ℚ))^2 ≤ 1 := pow_le_one₀ (by positivity) h1
    linarith
  have hp := improve_safe ht hc hl w (target (vector L) u (1/s)) hd hu (4*s^2) h hL
  have he : (step s:ℝ) = (1/(s:ℝ))^2/2 := by simp [step]
  rw [he] at hp
  exact hp

end Tight.Exec
#print axioms Tight.Exec.project_safe
