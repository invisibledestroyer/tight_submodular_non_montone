import FairClipLaw

/-! A finite, symmetric scalar noise. Its alphabet may be arbitrarily
large. The size bound for the final law does not use its cardinality. -/
noncomputable section
namespace Tight.Fair
open Finset

structure Noise where
  D : ℕ
  p : Fin (2*D+1) → ℝ
  nn : ∀ x, 0 ≤ p x
  total : ∑ x, p x = 1
  symm : ∀ x, p x.rev = p x

namespace Noise
variable (a : Noise)
abbrev X := Fin (2*a.D+1)
def val (x : a.X) : ℤ := x.val - (a.D:ℤ)
def moment : ℝ := ∑ x, a.p x * ((a.val x).natAbs:ℝ)

lemma val_mono : Monotone a.val := by
  intro i j h
  have hi : (i.val:ℤ) ≤ j.val := Int.ofNat_le.mpr h
  unfold val
  omega

lemma val_rev (x : a.X) : a.val x.rev = -a.val x := by
  have hx : x.val < 2*a.D+1 := x.isLt
  simp only [val,Fin.val_rev]
  omega

abbrev Raw (J : Type) (H : ℕ) := (J → a.X) × Fin (2*H) × Bool
variable {J : Type} {H : ℕ}

def signal (v : a.Raw J H) : (J → ℤ) × Fin (2*H) × Bool :=
  (fun j => a.val (v.1 j),v.2)

def flip : a.Raw J H ≃ a.Raw J H where
  toFun v := (fun j => (v.1 j).rev,v.2.1.rev,!v.2.2)
  invFun v := (fun j => (v.1 j).rev,v.2.1.rev,!v.2.2)
  left_inv v := by simp
  right_inv v := by simp

lemma signal_flip (v : a.Raw J H) :
    a.signal (a.flip v) = clipFlip Fin.rev (a.signal v) := by
  simp only [flip,Equiv.coe_fn_mk,signal,clipFlip,a.val_rev]
  rfl

def rate (H : ℕ) : ℝ := 1/(2*(H:ℝ))
theorem rate_total (hH : 0 < H) : ∑ _ : Fin (2*H), rate H = 1 := by
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,rate,Nat.cast_mul,Nat.cast_ofNat]
  field_simp

def auxMass (_w : Fin (2*H) × Bool) := rate H * (1/2:ℝ)

theorem aux_total (hH : 0 < H) : ∑ w : Fin (2*H) × Bool, auxMass w = 1 := by
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,auxMass,← mul_add]
  norm_num [rate_total hH]

theorem aux_assoc (hH : 0 < H) :
    DetRound.AssociatedAt (fun w : Fin (2*H) × Bool => auxMass w) id := by
  have hr : ∀ _ : Fin (2*H), 0 ≤ rate H := fun _ => by unfold rate; positivity
  have hb : ∀ _ : Bool, (0:ℝ) ≤ 1/2 := fun _ => by norm_num
  exact (DetRound.ordered hr (rate_total hH)).prod
    (DetRound.ordered hb (by norm_num [Fintype.sum_bool])) hr hb

end Noise
end Tight.Fair
#print axioms Tight.Fair.Noise.aux_assoc
