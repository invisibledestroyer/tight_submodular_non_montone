import DetOuter

namespace Tight.Exec.DetOuter
open Tight.FiniteLP Tight.Packing Tight.Greedy Tight.Outer

variable {n : ℕ} {E : Env (Fin n) ℝ} {M : Mat n}
    {cmp : ℝ → ℝ → Bool} {call : CompareCode ℝ n}
    {O : Greedy.Sub n} {w : Rate} {s b : ℕ} {B K α : ℝ}

/-- One local condition, before projection. No selected point or
trajectory and no final ratio is given as an input. -/
structure Pointwise (M : Mat n) (E : Env (Fin n) ℝ) (O : Greedy.Sub n)
    (K α : ℝ) (u : Point (Fin n)) (r : Reply ℝ n) : Prop where
  feasible : M.ind r.1
  direction : ∀ i, |r.2 i| ≤ K
  inequality : α * E.value O ≤ E.value r.1 + gap r.2 (Greedy.vertex O) u.real

theorem better_bounds (hc : ∀ x y, cmp x y = true ↔ x ≤ y)
    {A D : Greedy.Sub n} (ha : M.ind A) (hd : M.ind D) :
    (better cmp A D).Safe E w (w.value+w.value)
      (fun U => M.ind U ∧ E.value A ≤ E.value U ∧ E.value D ≤ E.value U) := by
  rw [better,Prog.Safe,Prog.Safe,Nat.add_sub_cancel,Prog.Safe]
  refine ⟨Nat.le_add_right _ _,le_refl _,?_⟩
  split
  · rename_i h
    exact ⟨hd,(hc _ _).mp h,le_rfl⟩
  rename_i h
  exact ⟨ha,le_rfl,le_of_not_ge (mt (hc _ _).mpr h)⟩

private lemma combine {s k V a r u p q g c : ℝ}
    (hs : 0 ≤ s) (hk : 0 ≤ k) (hcomp : V ≤ a + g)
    (hstep : q + 2*s*g ≤ p + c)
    (hind : k * (2*s*V - c) ≤ 2*s*k*r + q)
    (ha : a ≤ u) (hr : r ≤ u) :
    (k+1) * (2*s*V - c) ≤ 2*s*(k+1)*u + p := by
  have hp : 0 ≤ 2*s := mul_nonneg (by norm_num) hs
  linarith only [hstep,hind,mul_le_mul_of_nonneg_left hcomp hp,
    mul_le_mul_of_nonneg_left ha hp,mul_le_mul_of_nonneg_left hr (mul_nonneg hp hk)]

variable (ht : ∀ U, E.test U = true ↔ M.ind U)
    (hc : ∀ x y, cmp x y = true ↔ x ≤ y) (ho : M.ind O)
    (hs : 0 < s) (hk : 0 < K)
    (hloc : ∀ u : Point (Fin n), Hull M u.real →
      (call u B).Safe E w b (Pointwise M E O K α u))

include ht hc ho hs hk hloc
set_option maxHeartbeats 650000 in
theorem play_safe (k : ℕ) {L : Mixture (Fin n)} (hv : Reach M L) :
    (play cmp call s K B k L).Safe E w (k*stepCost b w n s)
      (fun I => M.ind I ∧
        (k:ℝ)*(2*s*(α*E.value O)-2*K*n) ≤ 2*s*k*E.value I +
          potential K s (Greedy.vertex O) (vector L)) := by
  induction k generalizing L with
  | zero =>
    rw [play,Prog.Safe]
    refine ⟨M.empty,?_⟩
    simp only [Nat.cast_zero,zero_mul,mul_zero,zero_add]
    exact mul_nonneg hk.le (mul_nonneg (pow_two_nonneg _) (Outer.sq_nonneg _ _))
  | succ k ih =>
    have hx : Hull M (point L).real := by rw [point_eq hv]; exact hv.hull
    let c := stepCost b w n s
    have he : (k+1)*c = b + ((4*s^2)*(n*w.test) + (k*c + (w.value+w.value))) := by
      rw [Nat.succ_mul]
      unfold c stepCost
      omega
    rw [play,he]
    apply (hloc _ hx).bind
    intro r hr
    have hpr := project_safe ht hc (full_range n) w hs hv.valid hv.unit (scaled K r.2)
    rw [List.length_finRange] at hpr
    apply hpr.bind
    intro U hU
    let P := Exec.region M cmp (List.finRange n) hc (full_range n)
    have hmem : P.mem (project P s (vector L) (scaled K r.2)) :=
      (project_spec P hs hv.hull (show P.mem (Greedy.vertex O) from Hull.point ho)
        (scaled_le hk hr.direction)).1
    have hu : Reach M U := ⟨hU.1,hU.2.1,hU.2.2.2.symm ▸ hmem⟩
    apply (ih hu).bind
    intro I hI
    apply (better_bounds (E := E) (w := w) hc hr.feasible hI.1).mono le_rfl
    rintro A ⟨hA,h₁,h₂⟩
    refine ⟨hA,?_⟩
    have hi := hr.inequality
    rw [point_eq hv] at hi
    have hp := pay P hs hk (x := vector L) hv.hull (o := Greedy.vertex O)
      (Hull.point ho) hr.direction
    rw [Nat.cast_succ]
    have hb := hI.2
    rw [hU.2.2.2] at hb
    exact combine (Nat.cast_nonneg _) (Nat.cast_nonneg _) hi hp hb h₁ h₂

end Tight.Exec.DetOuter
#print axioms Tight.Exec.DetOuter.play_safe
