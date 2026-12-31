import FairTape
import FairBitsOrder

/-! Positive association of the shared-threshold construction.
Use the reverse order for the threshold coordinate, so that all output
bits increase in the joint product order. -/
namespace Tight.Fair
open Finset Tight.DetRound
variable {I Ω : Type} [DecidableEq I] [Fintype I] [Fintype Ω]
    {μ : Ω → ℚ} {Z : Ω → Finset I} {N : ℕ}

private def prepend {k : ℕ} (p : Finset I × (Fin k → Finset I)) : Fin (k+1) → Finset I :=
  Fin.cons p.1 p.2

omit [DecidableEq I] [Fintype I] in
private lemma prepend_mono (k : ℕ) : Monotone (prepend (k := k) (I := I)) := by
  intro a b h i
  cases i using Fin.cases with
  | zero => exact h.1
  | succ j => simpa [prepend] using h.2 j

omit [DecidableEq I] [Fintype I] [Fintype Ω] in
private lemma prepend_map (Z : Ω → Finset I) (a : Ω) {k : ℕ} (o : Fin k → Ω) :
    (fun j : Fin (k+1) => Z ((Fin.cons a o : Fin (k+1) → Ω) j)) =
      prepend (Z a,fun j => Z (o j)) := by
  funext j
  cases j using Fin.cases <;> simp [prepend]

omit [DecidableEq I] [Fintype I] in
lemma tape_assoc (hn : ∀ a, 0 ≤ μ a) (ha : Associated (fun a => (μ a:ℝ)) Z) (k : ℕ) :
    AssociatedAt (fun o => (tapeMass μ k o:ℝ)) (fun o j => Z (o j)) := by
  induction k with
  | zero =>
    intro a b _ _
    simp [tapeMass]
  | succ k ih =>
    have hnn : ∀ o, 0 ≤ (tapeMass μ k o:ℝ) :=
      fun o => by exact_mod_cast tapeMass_nn hn k o
    have h := (ha.prod ih (fun a => by exact_mod_cast hn a) hnn).map (prepend_mono k)
    intro a b h₁ h₂
    specialize h a b h₁ h₂
    simp only [sum_tape_succ,prepend_map]
    simpa only [Fintype.sum_prod_type,mul_assoc,← mul_sum] using h

lemma reverse_uniform (hN : 0 < N) :
    AssociatedAt (fun _ : Fin N => 1/(N:ℝ)) (fun i => OrderDual.toDual i) := by
  have h : ∑ _t : Fin N, 1/(N:ℝ) = 1 := by simp [show (N:ℝ) ≠ 0 by positivity]
  exact ordered (Ω := (Fin N)ᵒᵈ) (μ := fun _ => 1/(N:ℝ)) (fun _ => by positivity) h

theorem shared_assoc (hn : ∀ a, 0 ≤ μ a) (ha : Associated (fun a => (μ a:ℝ)) Z)
    (hN : 0 < N) (k : ℕ) (x : I → ℝ) :
    Associated (fun w => (sharedMass N k μ w:ℝ)) (sharedSet k Z x) := by
  have hnn : ∀ o, 0 ≤ (tapeMass μ k o:ℝ) :=
    fun o => by exact_mod_cast tapeMass_nn hn k o
  have hp := (reverse_uniform hN).prod (tape_assoc hn ha k)
    (fun _ => by positivity) hnn
  let g : (Fin N)ᵒᵈ × (Fin k → Finset I) → Finset I :=
    fun w => out k x w.2 (OrderDual.ofDual w.1)
  have hg : Monotone g := by
    intro v w h
    exact (out_mono_bits k x (OrderDual.ofDual v.1) h.2).trans
      (out_antitone k x w.2 (show OrderDual.ofDual w.1 ≤ OrderDual.ofDual v.1 from h.1))
  simpa only [sharedSet,sharedMass,tapeSet,Rat.cast_mul,Rat.cast_div,Rat.cast_one,
    Rat.cast_natCast,g,OrderDual.ofDual_toDual] using hp.map hg

end Tight.Fair
#print axioms Tight.Fair.tape_assoc
#print axioms Tight.Fair.shared_assoc
