import PackMixture

namespace Tight.Packing
open Tight.Sampling Tight.Exec Tight.Compare
variable {I R : Type} [DecidableEq I]

def foldMerge (l : List I) : Mixture I → ℚ → Finset I → Prog I R (Finset I)
  | [], _, A => .done A
  | (b,B)::L, a, A =>
      (merge l a b l.length A B).bind fun U => foldMerge l L (a+b) U

def roundMix (l : List I) : Mixture I → Prog I R (Finset I)
  | [] => .done ∅
  | (a,A)::L => foldMerge l L a A

variable {P : Finset I → Prop} {E : Env I R} {l : List I} {L : Mixture I}
  {A : Finset I} {a : ℚ}
  (M : Independent P) (ht : ∀ U, E.test U = true ↔ P U) (hl : Full l)

def mergeCost (w : Rate) (n : ℕ) := n * stepCost w n

include M ht hl

lemma fold_safe (w : Rate) (ha : 0 < a) (hA : P A) (h : Valid P L) :
    (foldMerge l L a A).Safe E w (L.length * mergeCost w l.length) P := by
  induction L generalizing a A with
  | nil => exact hA
  | cons z L ih =>
    rcases z with ⟨b,B⟩
    obtain ⟨hb,hB,hL⟩ := valid_cons.mp h
    rw [foldMerge,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact (merge_safe M ht hl ha hb w hA hB (diff_bound hl.2 A B)).bind
      (fun _ hp => ih (add_pos ha hb) hp hL)

lemma round_safe (w : Rate) (h : Valid P L) :
    (roundMix l L).Safe E w ((L.length-1) * mergeCost w l.length) P := by
  rcases L with _ | ⟨⟨a,A⟩,L⟩
  · exact M.empty
  obtain ⟨ha,hA,hL⟩ := valid_cons.mp h
  exact fold_safe M ht hl w ha hA hL

lemma fold_mean {f : Finset I → ℝ} (hf : Submodular f)
    (ha : 0 < a) (hA : P A) (h : Valid P L) (hu : a + total L = 1) :
    draw l (vector ((a,A)::L)) f ≤ (foldMerge l L a A).mean E f := by
  induction L generalizing a A with
  | nil =>
    simp only [total,add_zero] at hu
    subst a
    have he : vector [(1,A)] = vertex A := by
      ext e
      rw [vector_cons]
      simp [vector,coord]
    have hs : A ⊆ l.toFinset := fun i _ => List.mem_toFinset.mpr (hl.2 i)
    rw [he,at_vertex,Finset.inter_eq_right.mpr hs,foldMerge,Prog.mean]
  | cons z L ih =>
    rcases z with ⟨b,B⟩
    obtain ⟨hb,hB,hL⟩ := valid_cons.mp h
    rw [total,← add_assoc] at hu
    have hz (X Y : Finset I) (hx : P X) (hy : P Y) : ProbVec (pair (vector L) a b X Y) := by
      rw [← vector_pair]
      exact Valid.prob (valid_cons.mpr ⟨ha,hx,valid_cons.mpr ⟨hb,hy,hL⟩⟩)
        (by rw [total,total,← add_assoc,hu])
    have hk := diff_bound hl.2 A B
    rw [foldMerge,Prog.mean_bind,vector_pair]
    refine (merge_mean M ht hl ha hb hf (vector L) hz hA hB hk).trans ?_
    apply (merge_safe M ht hl ha hb ⟨0,0,0⟩ hA hB hk).mean_mono
    intro U hU
    rw [← vector_merge]
    exact ih (add_pos ha hb) hU hL hu

theorem round_mean {f : Finset I → ℝ} (hf : Submodular f) (h : Valid P L) (hu : total L = 1) :
    draw l (vector L) f ≤ (roundMix l L).mean E f := by
  rcases L with _ | ⟨⟨a,A⟩,L⟩
  · simp [total] at hu
  obtain ⟨ha,hA,hL⟩ := valid_cons.mp h
  exact fold_mean M ht hl hf ha hA hL hu

end Tight.Packing
#print axioms Tight.Packing.round_safe
#print axioms Tight.Packing.round_mean
