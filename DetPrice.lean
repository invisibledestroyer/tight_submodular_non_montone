import DetPriceBound

namespace Tight.FiniteLP.Stage
open Finset Tight.LocalMoves Tight.Compare
variable {n : ℕ} {A : Type} [Fintype A] (s : Stage) (u : Point (Fin n))
    (d : DenseList s u A) (f : Finset (Fin n) → ℝ)
    (a : State (Fin n) (s.Color n)) (g : s.g.Dense → Fin n → ℝ)
    {B : ℝ}

def D := s.g.B * (1 + 2 / s.γ)

lemma D_pos : 0 < s.D := by
  have hγ := s.γ_pos
  exact mul_pos (one_pos.trans_le s.g.one_le_B) (by positivity)

lemma arm_ratio (j : Fin s.g.d) {i : Fin n} (hi : i ∈ s.armSet u j) :
    |(s.g.p j:ℝ) / u.real i| ≤ 1 := by
  obtain ⟨hd,hj⟩ := (s.arm_mem u j i).mp hi
  have hx := s.arm_pos u j hi
  rw [abs_of_nonneg (div_nonneg (by exact_mod_cast (s.g.hp j).1.le) hx.le),div_le_one hx]
  have hu := (s.bounds hd (u.hi i)).1
  rw [hj] at hu
  exact Rat.cast_le.mpr hu

lemma dense_price_abs (hs : ∀ j i, i ∉ s.armSet u j.2 → g j i = 0)
    (hB : 0 ≤ B) (hg : ∀ j i, |g j i| ≤ B) (i : Fin n) :
    |∑ j : s.g.Dense,
      ((s.g.p j.2:ℝ)/u.real i) * (s.g.weights.neg j - s.g.weights.pos j) * g j i| ≤
      (∑ j, (s.g.weights.pos j + s.g.weights.neg j)) * B := by
  rw [sum_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro j _
  have ha : |(s.g.p j.2:ℝ) / u.real i * g j i| ≤ B := by
    by_cases hi : i ∈ s.armSet u j.2
    · rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (s.arm_ratio u j.2 hi)).trans (hg j i)
    simpa [hs j i hi] using hB
  have hw : |s.g.weights.neg j - s.g.weights.pos j| ≤
      s.g.weights.pos j + s.g.weights.neg j := by
    rw [abs_le]
    constructor <;> linarith only [s.g.weights.pos_nn j,s.g.weights.neg_nn j]
  rw [mul_comm _ (s.g.weights.neg j - s.g.weights.pos j),mul_assoc,abs_mul]
  exact mul_le_mul hw ha (abs_nonneg _)
    (add_nonneg (s.g.weights.pos_nn j) (s.g.weights.neg_nn j))

theorem dirDet_bound (hb : ∀ U, 0 ≤ f U ∧ f U ≤ B)
    (hs : ∀ j i, i ∉ s.armSet u j.2 → g j i = 0)
    (hg : ∀ j i, |g j i| ≤ 2*B / s.γ) (i : Fin n) :
    |s.dirDet u d f a g i| ≤ (s.D:ℝ)*B := by
  have hB := (hb ∅).1.trans (hb ∅).2
  have hγ : (0:ℝ) < s.γ := by exact_mod_cast s.γ_pos
  let K := (1+2/(s.γ:ℝ))*B
  have hK : B ≤ K := le_mul_of_one_le_left hB (le_add_of_nonneg_right (by positivity))
  have h₀ := hB.trans hK
  have h₁ : 2*B / s.γ ≤ K := by
    unfold K
    rw [add_mul,one_mul,div_mul_eq_mul_div]
    exact le_add_of_nonneg_left hB
  have hd := s.dense_price_abs u g hs h₀ (fun j k => (hg j k).trans h₁) i
  have ha := (s.dsDet_abs u d f a hb i).trans
    (mul_le_mul_of_nonneg_left hK (sum_nonneg (fun X _ => s.g.weights.sparse_nn X)))
  have ht : |s.g.weights.last*s.piDet u d f a i| ≤ s.g.weights.last*K := by
    rw [abs_mul,abs_of_nonneg s.g.weights.last_nn]
    exact mul_le_mul_of_nonneg_left ((s.piDet_abs u d f a hb i).trans hK) s.g.weights.last_nn
  have hn := sum_nonneg (s := univ) (fun j _ => s.g.weights.normal_nn j)
  rw [D,Rat.cast_mul,Rat.cast_add,Rat.cast_one,Rat.cast_div,Rat.cast_ofNat,
    mul_assoc,← s.g.weights_budget]
  change _ ≤ budget s.g.weights * K
  unfold dirDet budget
  apply (abs_sub _ _).trans
  apply (add_le_add ((abs_add_le _ _).trans (add_le_add hd ha)) ht).trans
  linarith only [h₀,mul_nonneg hn h₀]

theorem dirDet_size (hB : 0 < B) (hb : ∀ U, 0 ≤ f U ∧ f U ≤ n*B)
    (hs : ∀ j i, i ∉ s.armSet u j.2 → g j i = 0)
    (hg : ∀ j i, |g j i| ≤ 2*n*B / s.γ) (i : Fin n) :
    |s.dirDet u d f a g i| ≤ (s.D:ℝ)*(n:ℝ)^2*B := by
  apply (s.dirDet_bound u d f a g hb hs (fun j k => by rw [← mul_assoc]; exact hg j k) i).trans
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hB.le
  apply mul_le_mul_of_nonneg_left _ (show (0:ℝ) ≤ s.D by exact_mod_cast s.D_pos.le)
  exact_mod_cast (show n ≤ n^2 by nlinarith [Nat.zero_le n])

end Tight.FiniteLP.Stage
#print axioms Tight.FiniteLP.Stage.dirDet_bound
#print axioms Tight.FiniteLP.Stage.dirDet_size
