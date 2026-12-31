import ExecPlay

noncomputable section
namespace Tight.Exec
open Tight.FiniteLP Tight.Packing Tight.Sampling Tight.Greedy Tight.Outer
variable {n s : ℕ} {K : ℝ} {d o x : Vec n}

def scaled (K : ℝ) (d : Vec n) : Vec n := fun i => d i / K
def potential (K : ℝ) (s : ℕ) (o x : Vec n) : ℝ := K * ((s:ℝ)^2 * sq x o)

lemma scaled_le (hk : 0 < K) (hd : ∀ i, |d i| ≤ K) (i) : |scaled K d i| ≤ 1 := by
  rw [scaled,abs_div,abs_of_pos hk]
  exact (div_le_one hk).mpr (hd i)

lemma pay (P : Region n) (hs : 0 < s) (hk : 0 < K) (hx : P.mem x)
    (ho : P.mem o) (hd : ∀ i, |d i| ≤ K) :
    potential K s o (project P s x (scaled K d)) + 2*s*gap d o x ≤
      potential K s o x + 2*K*n := by
  have hp := (project_spec P hs hx ho (scaled_le hk hd)).2
  have he : K * gap (scaled K d) o x = gap d o x := by
    rw [gap,gap,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [scaled,← mul_assoc,mul_div_cancel₀ _ hk.ne']
  unfold potential
  rw [← he]
  linarith only [mul_le_mul_of_nonneg_left hp hk.le]

variable {η : ℚ} {gs : List Mesh} (h : LowerValid η gs)
  {M : Mat n} {E : Env (Fin n) ℝ} {l : List (Fin n)} {cmp : ℝ → ℝ → Bool}
  (ht : ∀ U, E.test U = true ↔ M.ind U)
  (hc : ∀ x y, cmp x y = true ↔ x ≤ y) (hl : Full l) (hs : 0 < s)
  {B : ℝ} (hb : ∀ U, 0 ≤ E.value U ∧ E.value U ≤ B)
  (hk : 0 < (h.scaleQ:ℝ) * B) {L : Mixture (Fin n)} (v : Reach M L)

def advanceCost (w : Rate) (n s : ℕ) :=
  n * h.unitCost w n + (4*s^2)*(n*w.test)

include ht hc hl hs hb hk v
lemma advance_safe (w : Rate) :
    (advance h cmp l s ((h.scaleQ:ℝ)*B) L).Safe E w (advanceCost h w l.length s)
      (fun U => Reach M U ∧ U.length ≤ L.length+4*s^2) := by
  apply (h.sampleDir_safe (point L) l E w hb).bind
  intro y hy
  let K := (h.scaleQ:ℝ)*B
  let P := Exec.region M cmp l hc hl
  apply (project_safe ht hc hl w hs v.valid v.unit (scaled K y)).mono le_rfl
  intro U hU
  have hmem : P.mem (project P s (vector L) (scaled K y)) :=
    (project_spec P hs v.hull (show P.mem 0 from P.start) (scaled_le hk hy)).1
  exact ⟨⟨hU.1,hU.2.1,hU.2.2.2.symm ▸ hmem⟩,hU.2.2.1⟩

theorem drift (ho : Hull M o) :
    let K := (h.scaleQ:ℝ)*B
    (advance h cmp l s K L).mean E (fun U => potential K s o (vector U)) +
        2*s*gap (h.direction (point L) l E.value) o (vector L) ≤
      potential K s o (vector L) + 2*K*n := by
  intro K
  let P := Exec.region M cmp l hc hl
  let F := fun U => potential K s o (vector U)
  let a := fun y => (projectRun cmp l s L (scaled K y)).mean E F
  let g := fun y => gap y o (vector L)
  have hd (y : Vec n) (hy : ∀ i, |y i| ≤ K) :
      -(potential K s o (vector L) + 2*K*n) ≤ -1*a y + (-(2*(s:ℝ)))*g y := by
    have he : a y = potential K s o (project P s (vector L) (scaled K y)) := by
      apply (project_safe ht hc hl ⟨0,0,0⟩ hs v.valid v.unit (scaled K y)).mean_eq
      intro U hU
      exact congrArg (potential K s o) hU.2.2.2
    rw [he]
    unfold g
    linarith only [pay P hs hk (x := vector L) v.hull (o := o) ho hy]
  have hm := (h.sampleDir_safe (point L) l E ⟨0,0,0⟩ hb).mean_affine_bound
    a g (-1) (-(2*(s:ℝ))) _ hd
  have he : (h.sampleDir (point L) l).mean E g = gap (h.direction (point L) l E.value) o (vector L) :=
    h.sampled_pairing (point L) l E hl (fun i => o i - vector L i)
  rw [he] at hm
  rw [advance,Prog.mean_bind]
  change (h.sampleDir (point L) l).mean E a + _ ≤ _
  linarith only [hm]

end Tight.Exec
#print axioms Tight.Exec.advance_safe
#print axioms Tight.Exec.drift
