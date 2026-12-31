import FairFloorGrid
import FairPush
import ExecMajor
import Mathlib.Data.Rat.Lemmas

/-! A common polynomially bounded denominator for all rounded atoms,
including sums over arbitrary fibres of a compression map. -/
noncomputable section
namespace Tight.Fair
open Finset Tight.Exec
variable {Ω B : Type} {D : ℕ} {q : Ω → ℚ} {β δ : ℝ}

def floorDen (β : ℝ) (t : ℕ) : ℕ := ⌈16*(t:ℝ)/β^2⌉₊ + 1
def robustDen (δ : ℝ) (t : ℕ) : ℕ := 2 * floorDen (δ/4) t

lemma floorDen_pos (β : ℝ) (t : ℕ) : 0 < floorDen β t := Nat.succ_pos _
lemma robustDen_pos (δ : ℝ) (t : ℕ) : 0 < robustDen δ t :=
  Nat.mul_pos (by decide) (floorDen_pos _ _)

lemma floorDen_error (hb : 0 < β) (t : ℕ) : (t:ℝ) / floorDen β t ≤ β^2/16 := by
  have hn : (0:ℝ) < floorDen β t := by exact_mod_cast floorDen_pos _ _
  have he : 16*(t:ℝ)/β^2 ≤ floorDen β t :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))
  rw [div_le_iff₀ hn]
  linarith only [(div_le_iff₀ (show 0 < β^2 by positivity)).mp he]

theorem major_floorDen (β : ℝ) {t : ℕ → ℕ} (ht : Major t) :
    Major (fun n => floorDen β (t n)) := by
  refine (((Major.const ⌈16/β^2⌉₊).mul ht).add (Major.const 1)).le ?_
  intro n
  apply Nat.add_le_add_right
  rw [Nat.ceil_le,Nat.cast_mul]
  have h := mul_le_mul_of_nonneg_right (Nat.le_ceil (16/β^2)) (Nat.cast_nonneg (t n))
  exact le_trans (le_of_eq (by ring)) h

theorem major_robustDen (δ : ℝ) {t : ℕ → ℕ} (ht : Major t) :
    Major (fun n => robustDen δ (t n)) :=
  (Major.const 2).mul (major_floorDen _ ht)

lemma nat_div_den (k N : ℕ) : ((k:ℚ)/N).den ∣ N := by
  rw [Rat.natCast_div_eq_divInt]
  exact Int.natCast_dvd_natCast.mp (Rat.den_dvd _ _)

lemma floorGrid_den (N : ℕ) (x : ℝ) : (floorGrid N x).den ∣ N := nat_div_den _ _

theorem massSum_den (hd : ∀ o, (q o).den ∣ D) (S : Finset Ω) :
    (∑ o ∈ S, q o).den ∣ D := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert o S ho ih =>
    rw [sum_insert ho]
    exact (Rat.add_den_dvd_lcm _ _).trans (Nat.lcm_dvd (hd o) ih)

variable [Fintype Ω]

theorem robustMass_den (hd : ∀ o, (q o).den ∣ D) (w : Ω ⊕ Bool) :
    (robustMass q w).den ∣ 2*D := by
  cases w with
  | inl o => exact (hd o).trans (dvd_mul_left _ _)
  | inr b =>
    have hs : (1 - ∑ o, q o).den ∣ D :=
      (Rat.sub_den_dvd_lcm _ _).trans (Nat.lcm_dvd (by simp) (massSum_den hd univ))
    have h₂ : ((2:ℚ)⁻¹).den ∣ 2 := by
      simpa only [Nat.cast_one,Nat.cast_ofNat,one_div] using (nat_div_den 1 2)
    rw [robustMass,div_eq_mul_inv,mul_comm 2]
    exact (Rat.mul_den_dvd _ _).trans (Nat.mul_dvd_mul hs h₂)

theorem packed_den (hd : ∀ o, (q o).den ∣ D) (e : Ω → B) (b : B) :
    (packed q e b).den ∣ D := by
  classical
  unfold packed
  apply massSum_den
  intro o
  split
  · exact hd o
  simp

end Tight.Fair
#print axioms Tight.Fair.major_robustDen
#print axioms Tight.Fair.robustMass_den
#print axioms Tight.Fair.packed_den
