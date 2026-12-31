import ExecBits

namespace Tight.Exec
namespace Rate

def charge (w : Rate) (h : ℕ) : Rate := ⟨w.test,w.value,h*w.coin⟩

end Rate

namespace Prog
variable {I R α : Type}

def cap (h : ℕ) : Prog I R α → Prog I R α
  | .done a => .done a
  | .check A k => .check A fun b => cap h (k b)
  | .read A k => .read A fun b => cap h (k b)
  | .toss p k => bits (fun r => cap h (k r)) h p

variable {t : Prog I R α} {E : Env I R} {Q : α → Prop} {w : Rate}
    {h b : ℕ}

theorem cap_fair (h : ℕ) (t : Prog I R α) : (t.cap h).Fair := by
  induction t with
  | done => trivial
  | check _ _ ih | read _ _ ih => exact ih
  | toss _ _ ih => exact bits_fair ih _ _

theorem cap_safe (hs : t.Safe E (w.charge h) b Q) : (t.cap h).Safe E w b Q := by
  induction t generalizing b with
  | done => exact hs
  | check _ _ ih | read _ _ ih =>
    rw [Safe] at hs
    rw [cap,Safe]
    exact ⟨hs.1,ih _ hs.2⟩
  | toss p k ih =>
    rw [Safe] at hs
    rw [cap]
    have hb : h*w.coin ≤ b := hs.2.2.1
    have he := bits_safe (fun r => ih r (hs.2.2.2 r)) h p
    rw [show (w.charge h).coin = h*w.coin from rfl,Nat.add_sub_of_le hb] at he
    exact he

lemma Safe.zero (ht : t.Safe E w b Q) : t.Safe E ⟨0,0,0⟩ 0 Q := by
  induction t generalizing b with
  | done => exact ht
  | check _ _ ih | read _ _ ih =>
    rw [Safe] at ht
    rw [Safe]
    exact ⟨le_rfl,ih _ ht.2⟩
  | toss p _ ih =>
    rw [Safe] at ht
    rw [Safe]
    exact ⟨ht.1,ht.2.1,le_rfl,fun r => ih r (ht.2.2.2 r)⟩

lemma Safe.range (ht : t.Safe E w b Q) {V : ℝ} {f : α → ℝ}
    (hf : ∀ a, Q a → 0 ≤ f a ∧ f a ≤ V) : 0 ≤ t.mean E f ∧ t.mean E f ≤ V :=
  ⟨(mean_const t E 0).symm.le.trans (ht.mean_mono fun a ha => (hf a ha).1),
    (ht.mean_mono (g := fun _ => V) fun a ha => (hf a ha).2).trans_eq (mean_const t E V)⟩

theorem cap_mean (h : ℕ) (ht : t.Safe E ⟨0,0,1⟩ b Q) {V : ℝ} (hv : 0 ≤ V) {f : α → ℝ}
    (hf : ∀ a, Q a → 0 ≤ f a ∧ f a ≤ V) :
    t.mean E f ≤ (t.cap h).mean E f + b*(V/2^h) := by
  induction t generalizing b with
  | done =>
    rw [cap,mean]
    exact le_add_of_nonneg_right (by positivity)
  | check _ _ ih | read _ _ ih =>
    rw [Safe] at ht
    rw [cap,mean,mean]
    exact ih _ ht.2
  | toss p k ih =>
    rw [Safe] at ht
    have hb : 1 ≤ b := ht.2.2.1
    have hp : (0:ℝ) ≤ p := by exact_mod_cast ht.1
    have hu : (p:ℝ) ≤ 1 := by exact_mod_cast ht.2.1
    have hs (r) : ((k r).cap h).Safe E ⟨0,0,0⟩ 0 Q := by
      apply cap_safe
      rw [Rate.charge,mul_zero]
      exact (ht.2.2.2 r).zero
    have hh := bits_mean (k := fun r => (k r).cap h) ht.1 ht.2.1 hv f
      ((hs false).range hf).1 ((hs true).range hf).2 h
    have ht' (r) := ih r (ht.2.2.2 r)
    have ha := ht' true
    have hc := ht' false
    dsimp only at ha hc
    rw [Nat.cast_sub hb,Nat.cast_one] at ha hc
    rw [cap,mean]
    linarith only [hh,mul_le_mul_of_nonneg_left ha hp,
      mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr hu)]

end Prog
end Tight.Exec
#print axioms Tight.Exec.Prog.cap_fair
#print axioms Tight.Exec.Prog.cap_mean
