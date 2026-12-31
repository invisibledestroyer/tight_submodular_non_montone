import ProductStage

namespace Tight.FiniteLP
open Tight.Sampling Tight.Compare
variable {I : Type} [DecidableEq I]

/-- The two ends of an ordered increment, equal for an absent element. -/
def cuts (e : I) (A : Finset I) : List I → Finset I × Finset I
  | [] => (A,A)
  | i::l => if e = i then (A,insert i A) else cuts e (insert i A) l

noncomputable def gains (f : Finset I → ℝ) (l : List I) (e : I) :=
  f (cuts e ∅ l).2 - f (cuts e ∅ l).1

lemma gains_prefix (f : Finset I → ℝ) {l : List I} (hl : l.Nodup) :
    PrefixGains f (gains f l) ∅ l := by
  suffices ∀ (A : Finset I) (p : List I) (g : I → ℝ), p.Nodup →
      (∀ e ∈ p, g e = f (cuts e A p).2 - f (cuts e A p).1) → PrefixGains f g A p from
    this ∅ l (gains f l) hl (fun _ _ => rfl)
  intro A p
  induction p generalizing A with
  | nil => intros; trivial
  | cons i p ih =>
    intro g hp h
    obtain ⟨hi,hn⟩ := List.nodup_cons.mp hp
    refine ⟨by simpa using hi,by simpa [cuts] using h i (by simp),ih _ g hn ?_⟩
    intro e he
    have hne : e ≠ i := by rintro rfl; exact hi he
    simpa [cuts,hne] using h e (List.mem_cons_of_mem _ he)

lemma gains_off (f : Finset I → ℝ) {l : List I} {e : I} (he : e ∉ l.toFinset) :
    gains f l e = 0 := by
  have h (A : Finset I) : (cuts e A l).2 = (cuts e A l).1 := by
    induction l generalizing A with
    | nil => rfl
    | cons i l ih =>
      simp only [List.toFinset_cons,Finset.mem_insert,not_or] at he
      simp only [cuts,if_neg he.1]
      exact ih he.2 _
  simp only [gains,h,sub_self]

namespace Stage
variable (s : Stage) (u : Point I) (l : List I)

def ordered := (l.filter (fun i => decide (s.sparse (u.x i)))).mergeSort
    (fun i j => decide (u.x j ≤ u.x i))

lemma ordered_spec (hl : Full l) : (s.ordered u l).Nodup ∧
    (∀ e, e ∈ s.ordered u l ↔ s.sparse (u.x e)) ∧
    (s.ordered u l).Pairwise (fun i j => u.real j ≤ u.real i) := by
  let le := fun i j => decide (u.x j ≤ u.x i)
  have htr (i j k : I) (h : le i j = true) (h' : le j k = true) : le i k = true := by
    simp [le] at *
    exact h'.trans h
  have htot (i j : I) : (le i j || le j i) = true := by
    simpa [le] using le_total (u.x j) (u.x i)
  refine ⟨(List.mergeSort_perm _ _).nodup_iff.mpr (hl.1.filter _),?_,?_⟩
  · intro e
    simp [ordered,hl.2 e]
  simpa [le,ordered,Point.real] using List.pairwise_mergeSort (le := le) htr htot
    (l.filter (fun i => decide (s.sparse (u.x i))))

end Stage
end Tight.FiniteLP
#print axioms Tight.FiniteLP.gains_prefix
#print axioms Tight.FiniteLP.Stage.ordered_spec
