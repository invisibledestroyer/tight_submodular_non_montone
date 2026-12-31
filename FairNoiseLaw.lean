import FairNoise
import FairIID
import FairThreshold

/-! The untruncated experiment. The only analytic input still needed
for this experiment concerns the expected payoff of the integer test. -/
noncomputable section
namespace Tight.Fair.Noise
open Finset DetRound
variable {J : Type} [Fintype J] {H : ℕ} (a : Noise)

def mass (v : a.Raw J H) : ℝ := iidMass a.p v.1 * auxMass v.2

lemma mass_nn (v : a.Raw J H) : 0 ≤ a.mass v :=
  mul_nonneg (iid_nn a.nn _) (by unfold auxMass rate; positivity)

lemma mass_flip (v : a.Raw J H) : a.mass (a.flip v) = a.mass v := by
  simp only [mass,flip,Equiv.coe_fn_mk,iidMass,a.symm,auxMass]

variable [DecidableEq J]

lemma mass_total (hH : 0 < H) : ∑ v : a.Raw J H, a.mass v = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [mass,← mul_sum,aux_total hH,mul_one,iid_total a.total]

lemma signal_assoc (hH : 0 < H) :
    AssociatedAt (fun w : a.Raw J H => a.mass w) a.signal := by
  have ha := (iid_assoc (J := J) a.nn a.total).prod (aux_assoc hH)
    (iid_nn a.nn) (fun _ => by unfold auxMass rate; positivity)
  have h : Monotone (fun v : a.Raw J H => a.signal v) := by
    intro v w h
    exact ⟨fun _ => a.val_mono (h.1 _),h.2⟩
  exact ha.map h

theorem abs_mean (hH : 0 < H) (j : J) :
    ∑ w : a.Raw J H, a.mass w * (((a.signal w).1 j).natAbs:ℝ) = a.moment := by
  rw [Fintype.sum_prod_type]
  simp only [mass,signal,mul_assoc,← mul_sum,← sum_mul,aux_total hH,one_mul]
  exact iid_test a.nn a.total (fun x => ((a.val x).natAbs:ℝ)) j

variable {n r m : ℕ}

def test (c : Fin n → CodeWord r m) (H : ℕ) (f : Finset (Fin n) → ℝ) :=
  ∑ v : Axis r m → a.X, iidMass a.p v *
    ∑ t : Fin (2*H), rate H * f (threshold c H (fun j => a.val (v j)) t)

theorem test_eq (c : Fin n → CodeWord r m) (H : ℕ) (f : Finset (Fin n) → ℝ) :
    a.test c H f =
      ∑ w : a.Raw (Axis r m) H, a.mass w * f (threshold c H (a.signal w).1 (a.signal w).2.1) := by
  simp only [test,mass,signal,Raw,auxMass,Fintype.sum_prod_type,Fintype.sum_bool,
    mul_sum,mul_assoc]
  refine sum_congr rfl fun v _ => sum_congr rfl fun t _ => ?_
  ring

end Tight.Fair.Noise
#print axioms Tight.Fair.Noise.abs_mean
#print axioms Tight.Fair.Noise.signal_assoc
#print axioms Tight.Fair.Noise.test_eq
