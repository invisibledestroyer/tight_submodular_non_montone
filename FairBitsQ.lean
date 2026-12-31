import FairAssoc

namespace Tight.Fair
open Finset Tight.Exec
variable {N : ℕ} {I Ω : Type} [DecidableEq I] [Fintype I]

def bitQ : (k : ℕ) → ℚ → (Fin k → Bool) → Fin N → Bool
  | 0, x, _, t => decide ((t.val:ℚ)/N < x)
  | k+1, x, b, t =>
    if x ≤ 1/2 then b 0 && bitQ k (2*x) (fun j => b j.succ) t
    else b 0 || bitQ k (2*x-1) (fun j => b j.succ) t

theorem bitQ_eq (k : ℕ) (x : ℚ) (b : Fin k → Bool) (t : Fin N) :
    bitQ k x b t = bit k (x:ℝ) b t := by
  induction k generalizing x with
  | zero =>
    have he : (t.val:ℚ)/N < x ↔ (t.val:ℝ)/N < (x:ℝ) := by
      rw [← Rat.cast_lt (K := ℝ),Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast]
    simp [bitQ,bit,he]
  | succ k ih =>
    have he : x ≤ 1/2 ↔ (x:ℝ) ≤ 1/2 := by
      rw [← Rat.cast_le (K := ℝ),Rat.cast_div,Rat.cast_one,Rat.cast_ofNat]
    simp only [bitQ,bit,he,ih,Rat.cast_mul,Rat.cast_sub,Rat.cast_one,Rat.cast_ofNat]

def sharedSetQ (k : ℕ) (Z : Ω → Finset I) (x : I → ℚ)
    (w : Fin N × (Fin k → Ω)) : Finset I :=
  univ.filter (fun i => bitQ k (x i) (fun j => decide (i ∈ Z (w.2 j))) w.1)

theorem sharedSetQ_eq (k : ℕ) (Z : Ω → Finset I) (x : I → ℚ)
    (w : Fin N × (Fin k → Ω)) :
    sharedSetQ k Z x w = sharedSet k Z (fun i => (x i:ℝ)) w := by
  simp only [sharedSetQ,bitQ_eq,sharedSet,tapeSet,out]

lemma shared_nested {n : ℕ} (k : ℕ) (Z : Ω → Finset (Fin n))
    (allowed : (Fin n → ℝ) → Prop) :
    FiniteLP.Stage.ArmNested allowed (sharedSet (N := N) k Z) := by
  intro x y _ _ w i h hi
  simp only [sharedSet,tapeSet,mem_out] at hi ⊢
  exact Bool.le_iff_imp.mp (bit_mono k _ _ h) hi

theorem shared_size (N k : ℕ) (Ω : Type) [Fintype Ω] :
    Fintype.card (Fin N × (Fin k → Ω)) = N * (Fintype.card Ω)^k := by simp

theorem major_shared (N k : ℕ) {A : ℕ → Type} [∀ n, Fintype (A n)]
    (h : Major (fun n => Fintype.card (A n))) :
    Major (fun n => Fintype.card (Fin N × (Fin k → A n))) := by
  simp only [shared_size]
  exact (Major.const N).mul (h.pow k)

end Tight.Fair
#print axioms Tight.Fair.bitQ_eq
#print axioms Tight.Fair.sharedSetQ_eq
#print axioms Tight.Fair.shared_nested
#print axioms Tight.Fair.major_shared
