import ExecBase

namespace Tight.Exec
open Tight.FiniteLP Tight.Sampling Tight.Greedy Tight.MatroidRun
variable {η : ℚ} {gs : List Mesh} (h : LowerValid η gs) {n : ℕ} {R : Type}

def core [Field R] (cmp : R → R → Bool) (l : List (Fin n)) :=
  (baseRead cmp l).bind fun b =>
    if cmp b 0 then .done ∅ else optimize h cmp l ((n:R)*b)

def ideal [Field R] (cmp : R → R → Bool) (n : ℕ) : Prog (Fin n) R (Finset (Fin n)) :=
  if n = 0 then .done ∅ else
  let l := List.finRange n
  (detect l).bind fun S => (core h cmp l).masked S

def idealCost (w : Rate) (n : ℕ) :=
  n*w.test + ((n+1)*w.value + optimizeCost h w n)

lemma full_range (n : ℕ) : Full (List.finRange n) := ⟨List.nodup_finRange n,by simp⟩

variable {M : Mat n} {E : Env (Fin n) ℝ} {l : List (Fin n)} {cmp : ℝ → ℝ → Bool}
  (ht : ∀ U, E.test U = true ↔ M.ind U)
  (hc : ∀ x y, cmp x y = true ↔ x ≤ y)
  (hf : Compare.Submodular E.value) (hn : ∀ U, 0 ≤ E.value U)

include ht hc hf hn
lemma core_safe (w : Rate) (hp : 0 < n) (hl : Full l) :
    (core h cmp l).Safe E w ((n+1)*w.value + optimizeCost h w n) M.ind := by
  have h₀ := base_safe hc E w l
  rw [full_length hl,base_full E hl] at h₀
  apply h₀.bind
  rintro a rfl
  split
  · exact M.empty
  rename_i hu
  have hb := lt_of_not_ge (mt (hc _ _).mpr hu)
  exact optimize_safe h ht hc hl hp (fun U => ⟨hn U,full_domain E.value hp hf (hn ∅) U⟩)
    (mul_pos (Nat.cast_pos.mpr hp) hb) hf w

lemma core_mean (hp : 0 < n) (hl : Full l) {V : ℝ} (hV : 0 ≤ V)
    (O : Finset (Fin n)) (ho : M.ind O) (he : E.value O = V)
    (opt : ∀ U, M.ind U → E.value U ≤ V) (hB : baseValue E.value ≤ V) :
    ((FiniteLP.floor gs:ℝ)-4*η)*V ≤ (core h cmp l).mean E E.value := by
  subst V
  have h₀ := base_safe hc E ⟨0,0,0⟩ l
  rw [base_full E hl] at h₀
  rw [core,h₀.fixed]
  split
  · rename_i hu
    have hv := (full_domain E.value hp hf (hn ∅) O).trans
      (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) ((hc _ _).mp hu))
    rw [le_antisymm hv hV,mul_zero,Prog.mean]
    exact hn ∅
  rename_i hu
  have hb := lt_of_not_ge (mt (hc _ _).mpr hu)
  exact optimize_mean h ht hc hl hp (fun U => ⟨hn U,full_domain E.value hp hf (hn ∅) U⟩)
    (mul_pos (Nat.cast_pos.mpr hp) hb) hf O ho opt (mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg _))

theorem ideal_safe (w : Rate) : (ideal h cmp n).Safe E w (idealCost h w n) M.ind := by
  unfold ideal
  split
  · exact M.empty
  rename_i hne
  have hd := detect_safe E w (List.finRange n)
  rw [List.length_finRange] at hd
  apply hd.bind
  rintro S rfl
  rw [Prog.masked_safe]
  exact core_safe h ht hc (E := mask E _) (mask_sub hf _) (fun _ => hn _)
    w (Nat.pos_of_ne_zero hne) (full_range n)

theorem ideal_mean (O : Finset (Fin n)) (ho : M.ind O) (opt : ∀ U, M.ind U → E.value U ≤ E.value O) :
    ((FiniteLP.floor gs:ℝ)-4*η)*E.value O ≤ (ideal h cmp n).mean E E.value := by
  unfold ideal
  split
  · rename_i he
    have hO : O = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero
      ((Finset.card_le_univ O).trans_eq ((Fintype.card_fin n).trans he)))
    have h₁ : (FiniteLP.floor gs:ℝ) ≤ 1 := by exact_mod_cast (floor_mem gs).2
    have h₂ : (0:ℝ) < η := by exact_mod_cast h.1
    rw [hO,Prog.mean]
    exact mul_le_of_le_one_left (hn ∅) (by linarith)
  rename_i hne
  let l := List.finRange n
  let D := mask E (alive E l)
  let w : Rate := ⟨0,0,0⟩
  have hl := full_range n
  have hs := core_safe h (E := D) ht hc (mask_sub hf _) (fun _ => hn _)
    w (Nat.pos_of_ne_zero hne) hl
  rw [(detect_safe E w l).fixed,Prog.masked_mean]
  have hi (A) (ha : M.ind A) : D.value A = E.value A := mask_ind ht hl ha
  exact (core_mean h (E := D) ht hc (mask_sub hf _) (fun _ => hn _)
    (Nat.pos_of_ne_zero hne) hl (hn O) O ho (hi O ho)
    (fun A ha => (hi A ha).le.trans (opt A ha)) (mask_base ht l opt)).trans
      (hs.mean_mono (fun A ha => (hi A ha).le))

end Tight.Exec
#print axioms Tight.Exec.ideal_safe
#print axioms Tight.Exec.ideal_mean
