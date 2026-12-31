import GridDensities
import Mathlib.Data.Nat.Find

/-! First covering rule of Definition 5. The search terminates by geometric growth. -/
namespace Tight.FiniteLP
abbrev Cutoff := {c : ℚ // 0 < c ∧ c < 1}

namespace Cutoff
variable (c : Cutoff) {η : ℚ}

def level (η : ℚ) (n : ℕ) := (c:ℚ)*(1+η)^n

@[simp] lemma level_zero (η : ℚ) : c.level η 0 = c := by simp [level]

lemma level_succ (η : ℚ) (n : ℕ) : c.level η (n+1) = (1+η)*c.level η n := by
  unfold level
  rw [pow_succ]
  ring

lemma level_pos (he : 0 < η) (n : ℕ) : 0 < c.level η n :=
  mul_pos c.property.1 (pow_pos (by linarith) _)

lemma reach (he : 0 < η) : ∃ n : ℕ, 1 ≤ c.level η (n+1) := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (1/(c:ℚ)) (show (1:ℚ) < 1+η by linarith)
  refine ⟨n,?_⟩
  have h : 1 ≤ c.level η n := by
    rw [level,mul_comm]
    exact (div_le_iff₀ c.property.1).mp hn.le
  rw [level_succ]
  exact h.trans (le_mul_of_one_le_left (c.level_pos he n).le (by linarith))

def lastIndex (he : 0 < η) := Nat.find (c.reach he)

lemma stops (he : 0 < η) : 1 ≤ c.level η (c.lastIndex he + 1) :=
  Nat.find_spec (c.reach he)

lemma before_stop (he : 0 < η) {n : ℕ} (hn : n ≤ c.lastIndex he) :
    c.level η n < 1 := by
  cases n with
  | zero => simpa using c.property.2
  | succ n => exact lt_of_not_ge (Nat.find_min (c.reach he) (show n < c.lastIndex he from hn))

def cover (he : 0 < η) : Densities where
  d := c.lastIndex he + 1
  p i := c.level η i.val
  hd := Nat.succ_pos _
  hp i := ⟨c.level_pos he _,c.before_stop he (Nat.le_of_lt_succ i.isLt)⟩

lemma reach_x (he : 0 < η) (x : ℚ) (hu : x ≤ 1) : ∃ n : ℕ, x ≤ c.level η (n+1) :=
  ⟨c.lastIndex he,hu.trans (c.stops he)⟩

def classify (he : 0 < η) (x : ℚ) (hu : x ≤ 1) : Fin (c.cover he).d :=
  ⟨Nat.find (c.reach_x he x hu),Nat.lt_succ_of_le
    (Nat.find_min' (c.reach_x he x hu) (hu.trans (c.stops he)))⟩

lemma classify_spec (he : 0 < η) (x : ℚ) (hl : (c:ℚ) ≤ x) (hu : x ≤ 1) :
    let j := c.classify he x hu
    (c.cover he).p j ≤ x ∧ x ≤ (1+η)*(c.cover he).p j := by
  dsimp only [cover,classify]
  refine ⟨?_,by rw [← level_succ]; exact Nat.find_spec (c.reach_x he x hu)⟩
  cases en : Nat.find (c.reach_x he x hu) with
  | zero => rwa [level_zero]
  | succ k =>
    exact (lt_of_not_ge (Nat.find_min (c.reach_x he x hu)
      (show k < Nat.find (c.reach_x he x hu) by rw [en]; exact Nat.lt_succ_self _))).le

lemma covers_real (he : 0 < η) {x : ℝ} (hl : ((c:ℚ):ℝ) ≤ x) (hu : x ≤ 1) :
    ∃ j, ((c.cover he).p j:ℝ) ≤ x ∧ x ≤ (1+(η:ℝ))*(c.cover he).p j := by
  have h : x ≤ (c.level η (c.lastIndex he+1):ℝ) := hu.trans (by exact_mod_cast c.stops he)
  have H : ∃ n : ℕ, x ≤ (c.level η (n+1):ℝ) := ⟨_,h⟩
  let n := Nat.find H
  have hn : n ≤ c.lastIndex he := Nat.find_min' H h
  refine ⟨⟨n,Nat.lt_succ_of_le hn⟩,?_,?_⟩
  · change (c.level η n:ℝ) ≤ x
    cases en : n with
    | zero => rwa [level_zero]
    | succ k =>
      exact (lt_of_not_ge (Nat.find_min H (show k < n by rw [en]; exact Nat.lt_succ_self _))).le
  have hx : x ≤ (c.level η (n+1):ℝ) := Nat.find_spec H
  rw [level_succ,Rat.cast_mul,Rat.cast_add,Rat.cast_one] at hx
  exact hx

end Cutoff
end Tight.FiniteLP
#print axioms Tight.FiniteLP.Cutoff.classify_spec
#print axioms Tight.FiniteLP.Cutoff.covers_real
