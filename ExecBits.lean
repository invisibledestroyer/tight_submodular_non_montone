import ExecMean

/-! Fixed-depth binary comparison for a rational Bernoulli request.
At most one of the two branches still contains a fractional threshold. -/
namespace Tight.Exec.Prog
variable {I R α : Type}

def Fair : Prog I R α → Prop
  | .done _ => True
  | .check _ k => ∀ r, (k r).Fair
  | .read _ k => ∀ r, (k r).Fair
  | .toss p k => p = 1/2 ∧ ∀ r, (k r).Fair

def bits (k : Bool → Prog I R α) : ℕ → ℚ → Prog I R α
  | 0, _ => k false
  | h+1, p => .toss (1/2) fun r =>
    if 2*p ≤ 1 then (if r then bits k h (2*p) else k false)
    else (if r then k true else bits k h (2*p-1))

variable {k : Bool → Prog I R α} {E : Env I R} {w : Rate} {Q : α → Prop}
  {b : ℕ}

lemma bits_fair (hk : ∀ r, (k r).Fair) (h : ℕ) (p : ℚ) : (bits k h p).Fair := by
  induction h generalizing p with
  | zero => exact hk false
  | succ h ih =>
    rw [bits,Fair]
    refine ⟨rfl,?_⟩
    rintro (_|_) <;> split <;> first | exact hk _ | exact ih _

lemma bits_safe (hk : ∀ r, (k r).Safe E w b Q) (h : ℕ) (p : ℚ) :
    (bits k h p).Safe E w (h*w.coin+b) Q := by
  induction h generalizing p with
  | zero => simpa only [bits,zero_mul,zero_add] using hk false
  | succ h ih =>
    rw [bits,Safe,Nat.succ_mul,show h*w.coin+w.coin+b-w.coin = h*w.coin+b by omega]
    refine ⟨by norm_num,by norm_num,by omega,?_⟩
    have h' (r) := (hk r).mono (Nat.le_add_left b (h*w.coin)) (fun _ => id)
    rintro (_|_) <;> split <;> first | exact h' _ | exact ih _

lemma bits_mean {p : ℚ} (hp : 0 ≤ p) (hu : p ≤ 1) {V : ℝ} (hv : 0 ≤ V)
    (f : α → ℝ) (hlo : 0 ≤ (k false).mean E f) (hhi : (k true).mean E f ≤ V)
    (h : ℕ) :
    p * (k true).mean E f + (1-(p:ℝ)) * (k false).mean E f ≤
      (bits k h p).mean E f + V/2^h := by
  induction h generalizing p with
  | zero =>
    rw [bits,pow_zero,div_one]
    have ha : (0:ℝ) ≤ p := by exact_mod_cast hp
    have hb : (p:ℝ) ≤ 1 := by exact_mod_cast hu
    linarith only [mul_nonneg ha hlo,mul_le_mul_of_nonneg_left hhi ha,
      mul_le_of_le_one_left hv hb]
  | succ h ih =>
    rw [bits,mean,pow_succ,← div_div]
    by_cases he : 2*p ≤ 1
    · have hi := ih (show 0 ≤ 2*p by positivity) he
      push_cast at hi
      simp only [he,if_true,Bool.false_eq_true,if_false,Rat.cast_div,Rat.cast_one,
        Rat.cast_ofNat]
      linarith only [hi]
    have hi := ih (show 0 ≤ 2*p-1 by linarith) (by linarith only [hu])
    push_cast at hi
    simp only [he,if_true,Bool.false_eq_true,if_false,Rat.cast_div,Rat.cast_one,
      Rat.cast_ofNat]
    linarith only [hi]

end Tight.Exec.Prog
#print axioms Tight.Exec.Prog.bits_safe
#print axioms Tight.Exec.Prog.bits_mean
