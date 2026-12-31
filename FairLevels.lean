import DetIndependent

/-! Exact interpolation on a fixed rational grid using fair binary
levels and a shared threshold. The error after k levels is bounded
pointwise, and averaging the threshold recovers each grid probability. -/
namespace Tight.Fair
open Finset Tight.ThresholdLaw
variable {N : ℕ}

def biasQ : ℕ → ℚ → Fin N → ℚ
  | 0, x, t => if (t.val:ℚ)/N < x then 1 else 0
  | k+1, x, t => if x ≤ 1/2 then biasQ k (2*x) t / 2
    else (1+biasQ k (2*x-1) t)/2

noncomputable def bias : ℕ → ℝ → Fin N → ℝ
  | 0, x, t => if (t.val:ℝ)/N < x then 1 else 0
  | k+1, x, t => if x ≤ 1/2 then bias k (2*x) t / 2
    else (1+bias k (2*x-1) t)/2

theorem biasQ_cast (k : ℕ) (x : ℚ) (t : Fin N) :
    (biasQ k x t:ℝ) = bias k (x:ℝ) t := by
  induction k generalizing x with
  | zero =>
    have he : (t.val:ℚ)/N < x ↔ (t.val:ℝ)/N < (x:ℝ) := by
      rw [← Rat.cast_lt (K := ℝ),Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast]
    simp [bias,biasQ,he,apply_ite Rat.cast]
  | succ k ih =>
    have he : x ≤ 1/2 ↔ (x:ℝ) ≤ 1/2 := by
      rw [← Rat.cast_le (K := ℝ),Rat.cast_div,Rat.cast_one,Rat.cast_ofNat]
    simp only [biasQ,bias,he,apply_ite Rat.cast,Rat.cast_div,Rat.cast_add,
      Rat.cast_one,Rat.cast_ofNat,ih,Rat.cast_mul,Rat.cast_sub]

@[simp] theorem bias_zero (k : ℕ) (t : Fin N) : bias k 0 t = 0 := by
  induction k with
  | zero =>
    have ht : (0:ℝ) ≤ (t.val:ℝ)/N := by positivity
    simp [bias,not_lt.mpr ht]
  | succ k ih => norm_num [bias,ih]

@[simp] theorem bias_one (k : ℕ) (t : Fin N) : bias k 1 t = 1 := by
  induction k with
  | zero =>
    have hn : (0:ℝ) < N := by exact_mod_cast Nat.zero_lt_of_lt t.isLt
    have ht : (t.val:ℝ)/N < 1 := (div_lt_one hn).mpr (by exact_mod_cast t.isLt)
    simp [bias,ht]
  | succ k ih => norm_num [bias,ih]

lemma bias_unit (k : ℕ) (x : ℝ) (t : Fin N) :
    0 ≤ bias k x t ∧ bias k x t ≤ 1 := by
  induction k generalizing x with
  | zero => rw [bias]; split <;> simp
  | succ k ih =>
    rw [bias]
    split
    · constructor <;> linarith only [(ih (2*x)).1,(ih (2*x)).2]
    constructor <;> linarith only [(ih (2*x-1)).1,(ih (2*x-1)).2]

theorem bias_prob (k : ℕ) (t : Fin N) {x : ℝ} (_hx : 0 ≤ x ∧ x ≤ 1) :
    0 ≤ bias k x t ∧ bias k x t ≤ 1 := bias_unit k x t

theorem bias_error (k : ℕ) (t : Fin N) {x : ℝ} (hx : 0 ≤ x ∧ x ≤ 1) :
    |bias k x t - x| ≤ 1/(2:ℝ)^k := by
  induction k generalizing x with
  | zero =>
    rw [pow_zero,div_one,abs_le]
    obtain ⟨h₁,h₂⟩ := bias_unit 0 x t
    constructor <;> linarith only [h₁,h₂,hx.1,hx.2]
  | succ k ih =>
    have he : 1/(2:ℝ)^(k+1) = (1/(2:ℝ)^k)/2 := by rw [pow_succ]; field_simp
    rw [bias,he,abs_le]
    split
    · rename_i hl
      obtain ⟨ha,hb⟩ := abs_le.mp (ih (x := 2*x)
        (by constructor <;> linarith only [hx.1,hl]))
      constructor <;> linarith only [ha,hb]
    rename_i hu
    obtain ⟨ha,hb⟩ := abs_le.mp (ih (x := 2*x-1)
      (by constructor <;> linarith only [hx.2,hu]))
    constructor <;> linarith only [ha,hb]

lemma level_low (hN : 0 < N) {x : ℝ} (hx : Level N x) (hl : x ≤ 1/2) :
    Level N (2*x) := by
  obtain ⟨m,_,rfl⟩ := hx
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  have h := (div_le_iff₀ hn).mp hl
  refine ⟨2*m,?_,by push_cast; ring⟩
  exact_mod_cast (show (2:ℝ)*m ≤ N by linarith only [h])

lemma level_high (hN : 0 < N) {x : ℝ} (hx : Level N x) (hu : 1/2 < x) :
    Level N (2*x-1) := by
  obtain ⟨m,hm,rfl⟩ := hx
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  have h := (lt_div_iff₀ hn).mp hu
  have h' : N ≤ 2*m := by exact_mod_cast (show (N:ℝ) ≤ 2*m by linarith only [h])
  refine ⟨2*m-N,by omega,?_⟩
  rw [Nat.cast_sub h',Nat.cast_mul,Nat.cast_ofNat]
  field_simp

theorem bias_mean (hN : 0 < N) (k : ℕ) {x : ℝ} (hx : Level N x) :
    (1/(N:ℝ))*(∑ t : Fin N, bias k x t) = x := by
  induction k generalizing x with
  | zero =>
    simp only [bias,mul_sum,mul_ite,mul_one,mul_zero]
    exact prob_true hN hx
  | succ k ih =>
    by_cases hl : x ≤ 1/2
    · simp only [bias,if_pos hl,← sum_div,← mul_div_assoc]
      rw [ih (level_low hN hx hl)]
      ring
    simp only [bias,if_neg hl,← sum_div,sum_add_distrib,sum_const,card_univ,
      Fintype.card_fin,nsmul_eq_mul,mul_one,← mul_div_assoc,mul_add]
    rw [one_div_mul_cancel (show (N:ℝ) ≠ 0 by positivity),
      ih (level_high hN hx (lt_of_not_ge hl))]
    ring

end Tight.Fair
#print axioms Tight.Fair.biasQ_cast
#print axioms Tight.Fair.bias_zero
#print axioms Tight.Fair.bias_one
#print axioms Tight.Fair.bias_prob
#print axioms Tight.Fair.bias_error
#print axioms Tight.Fair.bias_mean
