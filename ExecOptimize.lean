import ExecPlayMean

namespace Tight.Exec
open Tight.FiniteLP Tight.Packing Tight.Sampling Tight.Greedy Tight.Outer
variable {η : ℚ} {gs : List Mesh} (h : LowerValid η gs) {n : ℕ}
    {R : Type}

def startMix (n : ℕ) : Mixture (Fin n) := [(1,∅)]

lemma start_reach (M : Mat n) : Reach M (startMix n) := by
  have he : vector (startMix n) = Greedy.vertex ∅ := by
    funext i
    simp [startMix,vector,coord,Greedy.vertex]
  refine ⟨valid_cons.mpr ⟨zero_lt_one,M.empty,by simp [Valid]⟩,by simp [total,startMix],?_⟩
  rw [he]
  exact Hull.point M.empty

def ticks (n : ℕ) : ℕ := ⌈4 * h.scaleQ * (n:ℚ)^2 / η⌉₊

lemma ticks_spec (hn : 0 < n) :
    0 < ticks h n ∧ 4 * (h.scaleQ:ℝ) * n^2 ≤ ticks h n * (η:ℝ) := by
  have hη := h.1
  have hp := h.scale_pos
  refine ⟨Nat.ceil_pos.mpr (by positivity),?_⟩
  have hx : 4*h.scaleQ*(n:ℚ)^2 ≤ ticks h n * η := (div_le_iff₀ hη).mp (Nat.le_ceil _)
  have he := Rat.cast_le (K := ℝ) |>.mpr hx
  push_cast at he
  exact he

def optimize [Field R] (le : R → R → Bool) (l : List (Fin n)) (B : R) :=
  play h le l (ticks h n) ((h.scaleQ:R)*B) ((ticks h n)^2) (startMix n)

def optimizeCost (w : Rate) (n : ℕ) :=
  let s := ticks h n
  s^2 * iterationCost h w n s (1+s^2*(4*s^2))

variable {M : Mat n} {E : Env (Fin n) ℝ} {l : List (Fin n)} {cmp : ℝ → ℝ → Bool}
  (ht : ∀ U, E.test U = true ↔ M.ind U)
  (hc : ∀ x y, cmp x y = true ↔ x ≤ y) (hl : Full l) (hn : 0 < n)
  {B : ℝ} (hb : ∀ U, 0 ≤ E.value U ∧ E.value U ≤ B)
  (hk : 0 < B) (hf : Compare.Submodular E.value)

lemma full_length (hl : Full l) : l.length = n := by
  have he : l.toFinset = Finset.univ := Finset.ext fun i => by simp [hl.2 i]
  rw [← List.toFinset_card_of_nodup hl.1,he,Finset.card_univ,Fintype.card_fin]

include ht hc hl hn hb hk hf
theorem optimize_safe (w : Rate) :
    (optimize h cmp l B).Safe E w (optimizeCost h w n) M.ind := by
  have hp : (0:ℝ) < h.scaleQ := by exact_mod_cast h.scale_pos
  have hs := (ticks_spec h hn).1
  have ha := play_safe h ht hc hl hs hb (mul_pos hp hk) hf (start_reach M) w ((ticks h n)^2)
    (1+(ticks h n)^2*(4*(ticks h n)^2)) le_rfl
  rw [full_length hl] at ha
  exact ha

set_option maxHeartbeats 600000 in
theorem optimize_mean (O : Finset (Fin n)) (ho : M.ind O) (opt : ∀ U, M.ind U → E.value U ≤ E.value O)
    (hB : B ≤ n * E.value O) :
    ((FiniteLP.floor gs:ℝ)-4*η)*E.value O ≤ (optimize h cmp l B).mean E E.value := by
  let s := ticks h n
  let K := (h.scaleQ:ℝ)*B
  have hp : (0:ℝ) < h.scaleQ := by exact_mod_cast h.scale_pos
  obtain ⟨hs,hh⟩ := ticks_spec h hn
  have hK : 0 < K := mul_pos hp hk
  have hV := (hb O).1
  have hv : 3*K*n ≤ 2*s*(η:ℝ)*E.value O := by
    unfold K
    linarith only [mul_le_mul_of_nonneg_right hh hV,
      mul_le_mul_of_nonneg_left hB (show 0 ≤ (h.scaleQ:ℝ)*n by positivity),
      show 0 ≤ (h.scaleQ:ℝ)*n^2*E.value O by positivity]
  have hi := play_mean h ht hc hl hs hb hK hf (start_reach M) O ho opt (s^2)
  dsimp only at hi
  rw [Nat.cast_pow,potential] at hi
  have hd : sq (vector (startMix n)) (Greedy.vertex O) ≤ n :=
    diameter (Greedy.region M) (start_reach M).hull (Hull.point ho)
  have hs' : (0:ℝ) < s := by exact_mod_cast hs
  apply le_of_mul_le_mul_left _ (show 0 < 2*(s:ℝ)*s^2 by positivity)
  unfold optimize
  linarith only [hi,mul_le_mul_of_nonneg_left hv (pow_two_nonneg (s:ℝ)),
    mul_le_mul_of_nonneg_left hd (show 0 ≤ K*(s:ℝ)^2 by positivity)]

end Tight.Exec
#print axioms Tight.Exec.optimize_safe
#print axioms Tight.Exec.optimize_mean
