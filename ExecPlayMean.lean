import ExecPlayCost

noncomputable section
namespace Tight.Exec
open Tight.FiniteLP Tight.Packing Tight.Sampling Tight.Greedy Tight.Outer
variable {η : ℚ} {gs : List Mesh} (h : LowerValid η gs) {n s : ℕ}
  {M : Mat n} {E : Env (Fin n) ℝ} {l : List (Fin n)} {cmp : ℝ → ℝ → Bool}
  (ht : ∀ U, E.test U = true ↔ M.ind U)
  (hc : ∀ x y, cmp x y = true ↔ x ≤ y) (hl : Full l) (hs : 0 < s)
  {B : ℝ} (hb : ∀ U, 0 ≤ E.value U ∧ E.value U ≤ B)
  (hk : 0 < (h.scaleQ:ℝ) * B) (hf : Compare.Submodular E.value)
  {L : Mixture (Fin n)} (v : Reach M L)
  (O : Finset (Fin n)) (ho : M.ind O) (opt : ∀ U, M.ind U → E.value U ≤ E.value O)

include ht hc hl hs hb hk hf v ho opt
set_option maxHeartbeats 600000 in
theorem play_mean (k : ℕ) :
    let K := (h.scaleQ:ℝ)*B
    let T := 2*s*(((FiniteLP.floor gs:ℝ)-3*η)*E.value O) - 2*K*n
    (k:ℝ)*T ≤ (2*s*k)*(play h cmp l s K k L).mean E E.value +
      potential K s (Greedy.vertex O) (vector L) := by
  intro K T
  let o := Greedy.vertex O
  have hs' : 0 < (s:ℝ) := by exact_mod_cast hs
  induction k generalizing L with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,mul_zero,zero_add]
    exact mul_nonneg hk.le (mul_nonneg (pow_two_nonneg _) (Outer.sq_nonneg _ _))
  | succ k ih =>
    let w : Rate := ⟨0,0,0⟩
    let p := choose h cmp l L
    let a := advance h cmp l s K L
    let r := play h cmp l s K k
    let q := a.bind r
    let F := fun U => potential K s o (vector U)
    have hsaf := advance_safe h ht hc hl hs hb hk v w
    have hp := choose_safe h l ht hl hf (cmp := cmp) w v
    have hq := hsaf.bind (g := r) (fun U hU => play_safe h ht hc hl hs hb hk hf hU.1 w k
      (L.length+4*s^2+k*(4*s^2)) (Nat.add_le_add_right hU.2 _))
    have hw := compete_mean cmp (f := E.value) (fun _ _ => hc _ _) hp hq
    have hcomp := choose_mean h l ht hl hf hc (fun A => (hb A).1) O opt v
    have hd := drift h ht hc hl hs hb hk v (o := o) (Hull.point ho)
    have hprev := hsaf.mean_affine_bound (fun U => (r U).mean E E.value) F
      (2*s*k) 1 ((k:ℝ)*T) (fun U hU => by rw [one_mul]; exact ih hU.1)
    rw [one_mul,← Prog.mean_bind] at hprev
    change (k:ℝ)*T ≤ 2*s*k*q.mean E E.value + a.mean E F at hprev
    have step : T + a.mean E F ≤ 2*s*p.mean E E.value + F L := by
      unfold T
      change a.mean E F + _ ≤ F L + 2*K*n at hd
      change _ ≤ p.mean E E.value + _ at hcomp
      linarith only [hd,mul_le_mul_of_nonneg_left hcomp (show (0:ℝ) ≤ 2*s by positivity)]
    rw [play,Nat.cast_succ]
    change ((k:ℝ)+1)*T ≤ 2*s*(k+1)*(compete cmp p q).mean E E.value + F L
    have ha : p.mean E E.value ≤ (compete cmp p q).mean E E.value := hw.1
    have hb' : q.mean E E.value ≤ (compete cmp p q).mean E E.value := hw.2
    linarith only [hprev,step,mul_le_mul_of_nonneg_left ha
      (show (0:ℝ) ≤ 2*s by positivity),mul_le_mul_of_nonneg_left hb'
      (show (0:ℝ) ≤ 2*s*k by positivity)]

end Tight.Exec
#print axioms Tight.Exec.play_mean
