import LocalMoves
import ExecMajor

/-! Instantiate the local search with the actual residual independence test,
the pass-specific threshold and its rational iteration limit. -/
namespace Tight.FiniteLP.Stage
open Tight.Greedy Tight.LocalMoves Tight.Exec
variable (s : Stage)

def scanLimit (n : ℕ) : ℕ :=
  ⌊s.g.Rpass s.η / s.g.nu s.η * n^2⌋₊ + 1

def moveLimit (n h : ℕ) := s.scanLimit n * ((n+1)*(n*h+1))

def moveThreshold {R : Type} [Field R] (n : ℕ) (B : R) : R :=
  (s.g.nu s.η:R)*B/n

lemma major_scans : Major s.scanLimit := by
  apply (((Major.size.pow 2).ceil (s.g.Rpass s.η / s.g.nu s.η)).add (Major.const 1)).le
  intro n
  simp only [scanLimit,Nat.cast_pow]
  exact Nat.add_le_add_right (Nat.floor_le_ceil _) _

theorem major_moves {h : ℕ → ℕ} (hh : Major h) :
    Major (fun n => s.moveLimit n (h n)) :=
  s.major_scans.mul ((Major.size.add (Major.const 1)).mul
    ((Major.size.mul hh).add (Major.const 1)))

variable {n : ℕ} {B : ℝ}

theorem scan_margin (hn : 0 < n) (hb : 0 < B) :
    (s.g.Rpass s.η:ℝ) * n * B < s.scanLimit n * s.moveThreshold n B := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have hν : (0:ℝ) < s.g.nu s.η := by exact_mod_cast s.g.nu_pos s.pos
  have hq : s.g.Rpass s.η / s.g.nu s.η * (n:ℚ)^2 < (s.scanLimit n:ℚ) := by
    rw [scanLimit,Nat.cast_add,Nat.cast_one]
    exact Nat.lt_floor_add_one _
  have hr : (s.g.Rpass s.η:ℝ) / s.g.nu s.η * (n:ℝ)^2 < (s.scanLimit n:ℝ) := by
    exact_mod_cast hq
  rw [div_mul_eq_mul_div,div_lt_iff₀ hν] at hr
  rw [moveThreshold,← mul_div_assoc,lt_div_iff₀ hp]
  linarith only [mul_lt_mul_of_pos_right hr hb]

lemma threshold_eq (hn : 0 < n) (B : ℝ) :
    n * s.moveThreshold n B = (s.g.nu s.η:ℝ)*B := by
  exact mul_div_cancel₀ _ (show (n:ℝ) ≠ 0 by exact_mod_cast hn.ne')

variable {C R : Type} [Fintype C] [Encodable C]
    (u : Point (Fin n))

def search [Field R] (test : Greedy.Sub n → Bool) (Φ : State (Fin n) C → R)
    (le : R → R → Bool) (B : R) (c₀ : C) : State (Fin n) C :=
  run (s.resTest u test) Φ le (s.moveThreshold n B) (s.scanLimit n) c₀

theorem move_count :
    s.scanLimit n * (moves (Fin n) C).length = s.moveLimit n (Fintype.card C) := by
  rw [moves_length,Fintype.card_fin,moveLimit]

theorem search_spec {test : Greedy.Sub n → Bool} {M : Mat n}
    {le : ℝ → ℝ → Bool} {Φ : State (Fin n) C → ℝ}
    (ht : ∀ Y, test Y = true ↔ M.ind Y) (hx : Hull M u.real)
    (hc : ∀ a b, le a b = true ↔ a ≤ b)
    (hn : 0 < n) (hb : 0 < B) (c₀ : C)
    (h0 : 0 ≤ Φ (start c₀))
    (hu : ∀ a, s.res u M.ind a.W → Φ a ≤ (s.g.Rpass s.η:ℝ) * n * B) :
    Stable (s.res u M.ind) Φ (s.moveThreshold n B) (s.search u test Φ le B c₀) := by
  obtain ⟨hr,_,htest⟩ := s.residual_of_hull u M ht hx
  exact run_spec hr htest hc hu _ _ h0 (s.scan_margin hn hb)

end Tight.FiniteLP.Stage

#print axioms Tight.FiniteLP.Stage.major_moves
#print axioms Tight.FiniteLP.Stage.search_spec
