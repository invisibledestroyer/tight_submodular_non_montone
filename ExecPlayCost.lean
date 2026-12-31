import ExecDrift

namespace Tight.Exec
open Tight.FiniteLP Tight.Packing Tight.Sampling Tight.Greedy Tight.Outer

variable {η : ℚ} {gs : List Mesh} (h : LowerValid η gs) {n s : ℕ}
  {M : Mat n} {E : Env (Fin n) ℝ} {l : List (Fin n)} {cmp : ℝ → ℝ → Bool}
  (ht : ∀ U, E.test U = true ↔ M.ind U)
  (hc : ∀ x y, cmp x y = true ↔ x ≤ y) (hl : Full l) (hs : 0 < s)
  {B : ℝ} (hb : ∀ U, 0 ≤ E.value U ∧ E.value U ≤ B)
  (hk : 0 < (h.scaleQ:ℝ) * B) (hf : Compare.Submodular E.value)
  {L : Mixture (Fin n)} (v : Reach M L)

def iterationCost (w : Rate) (n s m : ℕ) :=
  h.candidateCost w n m + advanceCost h w n s + (w.value+w.value)

lemma cand_mono (w : Rate) (n : ℕ) {b c : ℕ} (hbc : b ≤ c) :
    h.candidateCost w n b ≤ h.candidateCost w n c :=
  Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.add_le_add_right hbc _)) _)

include ht hc hl hs hb hk hf v
theorem play_safe (w : Rate) (k m : ℕ) (hm : L.length + k*(4*s^2) ≤ m) :
    (play h cmp l s ((h.scaleQ:ℝ)*B) k L).Safe E w (k * iterationCost h w l.length s m) M.ind := by
  induction k generalizing L with
  | zero => exact M.empty
  | succ k ih =>
    rw [Nat.succ_mul] at hm
    have ha := choose_safe h l ht hl hf (cmp := cmp) w v
    have hcand := ha.mono (cand_mono h w l.length (show L.length ≤ m by omega)) (fun _ => id)
    have hn := advance_safe h ht hc hl hs hb hk v w
    have hu := hn.bind (g := play h cmp l s ((h.scaleQ:ℝ)*B) k)
      (fun U hU => ih hU.1 (by have := hU.2; omega))
    rw [play,Nat.succ_mul]
    refine (compete_safe cmp hcand hu).mono ?_ (fun _ => id)
    unfold iterationCost
    omega

end Tight.Exec
#print axioms Tight.Exec.play_safe
