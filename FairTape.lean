import FairBits

namespace Tight.Fair
open Finset
variable {N : ℕ} {I Ω : Type} [DecidableEq I] [Fintype I]

def tapeMass (μ : Ω → ℚ) (k : ℕ) (o : Fin k → Ω) := ∏ j, μ (o j)

noncomputable def tapeSet (Z : Ω → Finset I) (k : ℕ) (x : I → ℝ)
    (t : Fin N) (o : Fin k → Ω) := out k x (fun j => Z (o j)) t

def sharedMass (N k : ℕ) (μ : Ω → ℚ) (w : Fin N × (Fin k → Ω)) :=
  (1/(N:ℚ)) * tapeMass μ k w.2

noncomputable def sharedSet (k : ℕ) (Z : Ω → Finset I) (x : I → ℝ)
    (w : Fin N × (Fin k → Ω)) := tapeSet Z k x w.1 w.2

@[simp] lemma tapeMass_cons (μ : Ω → ℚ) (k : ℕ) (a : Ω) (o : Fin k → Ω) :
    tapeMass μ (k+1) (Fin.cons a o) = μ a * tapeMass μ k o := by
  simp only [tapeMass,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ]

lemma tapeSet_cons (Z : Ω → Finset I) (k : ℕ) (x : I → ℝ)
    (t : Fin N) (a : Ω) (o : Fin k → Ω) :
    tapeSet Z (k+1) x t (Fin.cons a o) =
      gate x (Z a) (tapeSet Z k (fun i => remBias (x i)) t o) := by
  simp only [tapeSet,out_succ,Fin.cons_zero,Fin.cons_succ]

lemma tapeMass_nn {μ : Ω → ℚ} (hn : ∀ a, 0 ≤ μ a) (k : ℕ) (o : Fin k → Ω) :
    0 ≤ tapeMass μ k o := prod_nonneg fun _ _ => hn _

lemma sharedMass_nn {μ : Ω → ℚ} (hn : ∀ a, 0 ≤ μ a) (k : ℕ)
    (w : Fin N × (Fin k → Ω)) : 0 ≤ sharedMass N k μ w :=
  mul_nonneg (by positivity) (tapeMass_nn hn _ _)

variable [Fintype Ω]

lemma tapeMass_total {μ : Ω → ℚ} (hu : ∑ a, μ a = 1) (k : ℕ) :
    ∑ o, tapeMass μ k o = 1 := by
  unfold tapeMass
  rw [← Fintype.prod_sum (fun (_ : Fin k) a => μ a)]
  simp [hu]

lemma sharedMass_total {μ : Ω → ℚ} (hu : ∑ a, μ a = 1) (hN : 0 < N) (k : ℕ) :
    ∑ w, sharedMass N k μ w = 1 := by
  simp [sharedMass,Fintype.sum_prod_type,← mul_sum,tapeMass_total hu,
    show (N:ℚ) ≠ 0 by positivity]

lemma sum_tape_succ (μ : Ω → ℚ) (k : ℕ) (f : (Fin (k+1) → Ω) → ℝ) :
    (∑ o, (tapeMass μ (k+1) o:ℝ)*f o) =
    ∑ a, (μ a:ℝ) * ∑ o : Fin k → Ω, (tapeMass μ k o:ℝ)*f (Fin.cons a o) := by
  let e : Ω × (Fin k → Ω) ≃ (Fin (k+1) → Ω) := Fin.consEquiv (fun _ => Ω)
  rw [← e.sum_comp (fun o => (tapeMass μ (k+1) o:ℝ)*f o),Fintype.sum_prod_type]
  simp only [e,Fin.consEquiv,Equiv.coe_fn_mk,tapeMass_cons,Rat.cast_mul,
    mul_sum,mul_assoc]

lemma sum_shared (μ : Ω → ℚ) (k : ℕ) (f : Fin N × (Fin k → Ω) → ℝ) :
    (∑ w, (sharedMass N k μ w:ℝ) * f w) =
      (1/(N:ℝ)) * ∑ t : Fin N, ∑ o, (tapeMass μ k o:ℝ) * f (t,o) := by
  simp only [Fintype.sum_prod_type,sharedMass,Rat.cast_mul,Rat.cast_div,Rat.cast_one,
    Rat.cast_natCast,mul_sum,mul_assoc]

end Tight.Fair
#print axioms Tight.Fair.sum_tape_succ
#print axioms Tight.Fair.tapeSet_cons
#print axioms Tight.Fair.sharedMass_total
