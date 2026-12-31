import DetOuterCollect
import DetDual

namespace Tight.Exec.DetOuter
open Finset Tight.Greedy Tight.FiniteLP Tight.Outer Tight.MatroidRun
variable {n : ℕ} {η : ℚ} {gs : List Mesh}

structure PassResult (s : Stage) (M : Mat n) (E : Env (Fin n) ℝ)
    (O : Greedy.Sub n) (K : ℝ) (u : Point (Fin n)) (r : Reply ℝ n) : Prop where
  feasible : M.ind r.1
  direction : ∀ i, |r.2 i| ≤ K
  inequality : (s.g.alpha:ℝ)*(1-4*(s.η:ℝ))*E.value (s.retained u O) ≤
    E.value r.1 + gap r.2 (Greedy.vertex O) u.real + s.η*E.value O

/-- The single-pass contract. A candidate and a direction are produced
without receiving the optimum or the benchmark value. -/
structure PassCorrect (s : Stage) (d : Limits) (p : Code ℝ) : Prop where
  pure : ∀ n u x, (p n u x).Pure
  local_bound : ∀ (n : ℕ) (M : Mat n) (E : Env (Fin n) ℝ) (O : Greedy.Sub n)
    (B : ℝ), Instance M E → M.ind O → (∀ U, M.ind U → E.value U ≤ E.value O) →
    0 < n → 0 < B → B = baseValue E.value → B ≤ E.value O →
    (∀ U, E.value U ≤ n*B) → ∀ (w : Rate) (u : Point (Fin n)), Hull M u.real →
    (p n u B).Safe E w (d.charge w n) (PassResult s M E O (size d n B) u)

structure PassSpec (s : Stage) (d : Limits) (p : Code ℝ) : Prop extends PassCorrect s d p where
  major : ∀ w, Major (d.charge w)

lemma mean_direction {m : ℕ} (hm : 0 < (m:ℝ)) {d : Fin m → Limits} {B : ℝ}
    (hB : 0 < B) (r : Fin m → Fin n → ℝ)
    (hr : ∀ j i, |r j i| ≤ size (d j) n B) (i : Fin n) :
    |(∑ j, r j i) / m| ≤ size (total d) n B := by
  rw [abs_div,abs_of_pos hm,div_le_iff₀ hm]
  apply (abs_sum_le_sum_abs _ _).trans
  exact (sum_le_sum (s := univ) (fun j _ =>
    (hr j i).trans (total_size d hB n j))).trans_eq (by simp [mul_comm])

noncomputable def full (p : Fin gs.length → Code ℝ) : Code ℝ :=
  fun n => compareAll realLE (fun j => p j n)

theorem correct_of_passes (h : LowerValid η gs) {d : Fin gs.length → Limits}
    {p : Fin gs.length → Code ℝ} (hp : ∀ j, PassCorrect (h.pass j) (d j) (p j)) :
    Correct (total d) ((FiniteLP.floor gs:ℝ)-6*η) (full (gs := gs) p) := by
  refine ⟨total_pos d,fun n => compareAll_pure realLE (fun j => (hp j).pure n),?_⟩
  intro n M E O B hi ho hopt hn hB hb hv hu w u hx
  let b := ∑ j, (d j).charge w n
  have hs (j) := ((hp j).local_bound n M E O B hi ho hopt hn hB hb hv hu w u hx).mono
    (show (d j).charge w n ≤ b from single_le_sum
      (f := fun k => (d k).charge w n) (fun _ _ => Nat.zero_le _) (mem_univ j))
    (fun _ => id)
  have ht := collect_safe realLE_iff hs (M := M) (fun _ _ hq => hq.feasible)
    (List.finRange gs.length)
  rw [List.length_finRange] at ht
  apply ht.bind (c := 0)
  rintro ⟨A,r⟩ ⟨ha,hr⟩
  have hk (j) := hr j (List.mem_finRange j)
  refine ⟨ha,mean_direction h.num_pos hB (fun j => (r j).2)
    (fun j => (hk j).1.direction),?_⟩
  exact h.det_average u E.value O hi.sub hi.nn (fun j => E.value (r j).1)
    (fun j => (r j).2) (fun j => (hk j).2) (fun j => (hk j).1.inequality)

theorem spec_of_passes (h : LowerValid η gs) {d : Fin gs.length → Limits}
    {p : Fin gs.length → Code ℝ} (hp : ∀ j, PassSpec (h.pass j) (d j) (p j)) :
    Spec (total d) ((FiniteLP.floor gs:ℝ)-6*η) (full (gs := gs) p) :=
  ⟨correct_of_passes h (fun j => (hp j).toPassCorrect),total_major (fun j => (hp j).major)⟩

theorem passes_suffice (build : ∀ s : Stage, ∃ d p, PassSpec s d p) : ImplementsPasses := by
  intro ε meshes h
  choose d p hp using (fun j => build (h.pass j))
  have he : 0 < (ε:ℝ) := by exact_mod_cast h.1
  have hf : (FiniteLP.floor meshes:ℝ) ≤ 1 := by exact_mod_cast (floor_mem meshes).2
  exact ⟨_,_,_,spec_of_passes h hp,by linarith only [he,hf],by linarith only [he]⟩

end Tight.Exec.DetOuter
#print axioms Tight.Exec.DetOuter.spec_of_passes
#print axioms Tight.Exec.DetOuter.passes_suffice
