import FairTailLoss
import FairSave
import FairRobust
import FairPush

namespace Tight.Fair
open Finset Sampling Compare
variable {I J T Ω : Type} [DecidableEq I] [Fintype I] [Fintype J] [Fintype T] [Fintype Ω]
    {l : List I} {δ : ℝ} {p : Ω → ℝ}
    (L : ℕ) (A : (J → ℤ) → T → Finset I) (V : Ω → (J → ℤ) × T × Bool)

omit [DecidableEq I] [Fintype T] in
lemma clip_on_ball (v : (J → ℤ) × T × Bool)
    (h : (∑ j, (v.1 j).natAbs) ≤ L * Fintype.card J) :
    clip L A v = A v.1 v.2.1 := by
  apply clip_inner
  · exact not_lt_of_ge ((sum_le_sum fun j _ =>
      show (v.1 j).toNat ≤ (v.1 j).natAbs by omega).trans h)
  exact not_lt_of_ge ((sum_le_sum fun j _ =>
    show ((-v.1) j).toNat ≤ (v.1 j).natAbs by simp only [Pi.neg_apply]; omega).trans h)

omit [Fintype T] in
theorem clip_lower (hl : Full l) (hd : 0 < δ) (hp : ∀ w, 0 ≤ p w)
    (hm : ∀ j, ∑ w, p w * (((V w).1 j).natAbs:ℝ) ≤ δ/16 * L)
    (f : Finset I → ℝ) (hf : Submodular f) (hn : ∀ U, 0 ≤ f U)
    (h : (1-δ/4)*draw l (fun _ => 1/2) f ≤ ∑ w, p w * f (A (V w).1 (V w).2.1)) :
    (1-δ/2)*draw l (fun _ => 1/2) f ≤ ∑ w, p w * f (clip L A (V w)) := by
  have ht := tail_loss (Y := fun w => A (V w).1 (V w).2.1)
    (Z := fun w => clip L A (V w)) hl hf hn hp (show 0 ≤ δ/16 by positivity)
    (norm_moment (fun w => (V w).1) L hm) (fun w => clip_on_ball L A (V w)) h
  rwa [show δ/4+4*(δ/16) = δ/2 by ring] at ht

def savePlus : Ω ⊕ Bool → Small J T L
  | .inl w => save L A (V w)
  | .inr b => .inr b

theorem save_layer {q : Ω → ℚ}
    (h : Layer l δ (robustMass q) (robustSet fun w => clip L A (V w))) :
    Layer l δ (packed (robustMass q) (savePlus L A V)) (restore L A) := by
  apply h.compress
  intro w
  cases w with
  | inl w => exact restore_save L A (V w)
  | inr b => rfl

end Tight.Fair
#print axioms Tight.Fair.clip_lower
#print axioms Tight.Fair.save_layer
