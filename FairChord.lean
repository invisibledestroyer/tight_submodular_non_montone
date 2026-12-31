import FairStability

/-! The fair-point estimates in §5.1. Both follow from comparable
chords of the multilinear extension, without any monotonicity of f. -/
namespace Tight.Fair
open Finset Sampling Compare
variable {I : Type} [DecidableEq I] [Fintype I]
    {l : List I} {f : Finset I → ℝ} {p : ℝ}

lemma half_prob : ProbVec (fun _ : I => (1:ℝ)/2) := fun _ => by norm_num

/-- The unrestricted maximum is at most four times the fair expectation.
The two comparable segments go through the half-thinned vertex. -/
theorem point_le_four (hl : Full l) (hf : Submodular f) (hn : ∀ U, 0 ≤ f U)
    (S : Finset I) : f S ≤ 4 * draw l (fun _ => 1/2) f := by
  have hv : ProbVec (vertex S) := by
    intro i
    by_cases hi : i ∈ S <;> simp [vertex,hi]
  have h := draw_near hl hf hn hv half_prob (t := 1/2) (by norm_num) (by
    intro i
    by_cases hi : i ∈ S <;> norm_num [vertex,hi])
  have hs : S ⊆ l.toFinset := fun i _ => List.mem_toFinset.mpr (hl.2 i)
  rw [at_vertex,inter_eq_right.mpr hs] at h
  linarith only [h]

theorem max_le_four (hl : Full l) (hf : Submodular f) (hn : ∀ U, 0 ≤ f U) :
    univ.sup' univ_nonempty f ≤ 4 * draw l (fun _ => 1/2) f :=
  sup'_le _ _ (fun S _ => point_le_four hl hf hn S)

/-- Equation (5.1), including both endpoint biases. Only one comparable
segment is needed because all biases move in the same direction. -/
theorem chord (hl : Full l) (hf : Submodular f) (hn : ∀ U, 0 ≤ f U)
    (hp : 0 ≤ p ∧ p ≤ 1) :
    (1 - 2*|p-1/2|) * draw l (fun _ => 1/2) f ≤ draw l (fun _ => p) f := by
  apply draw_near_ordered hl hf hn half_prob (fun _ => hp)
  · have h : |p-1/2| ≤ 1/2 := abs_le.mpr (by constructor <;> linarith only [hp.1,hp.2])
    exact ⟨by positivity,by linarith only [h]⟩
  · intro i
    constructor
    · linarith only [neg_le_abs (p-1/2)]
    linarith only [le_abs_self (p-1/2)]
  rcases le_total (1/2:ℝ) p with h|h
  · exact Or.inl (fun _ => h)
  exact Or.inr (fun _ => h)

/-- Averaging (5.1) over any finite random common bias gives the
loss term used in the comparison estimate (5.2). -/
theorem mean_chord {Ω : Type} [Fintype Ω] (hl : Full l) (hf : Submodular f)
    (hn : ∀ U, 0 ≤ f U) {μ p : Ω → ℝ} (hμ : ∀ o, 0 ≤ μ o)
    (hu : ∑ o, μ o = 1) (hp : ∀ o, 0 ≤ p o ∧ p o ≤ 1)
    {d : ℝ} (hd : ∑ o, μ o * |p o-1/2| ≤ d) :
    (1 - 2*d) * draw l (fun _ => 1/2) f ≤ ∑ o, μ o * draw l (fun _ => p o) f := by
  have h := sum_le_sum (s := univ) fun o _ =>
    mul_le_mul_of_nonneg_left (chord hl hf hn (hp o)) (hμ o)
  apply le_trans _ h
  let U := draw l (fun _ => 1/2) f
  have he (o : Ω) : μ o * ((1 - 2*|p o-1/2|) * U) = (μ o - 2*(μ o*|p o-1/2|))*U := by
    ring
  change (1 - 2*d)*U ≤ ∑ o, μ o * ((1 - 2*|p o-1/2|) * U)
  simp only [he,← sum_mul,sum_sub_distrib,← mul_sum,hu]
  apply mul_le_mul_of_nonneg_right _ (draw_nonneg hn half_prob)
  linarith only [hd]

end Tight.Fair
#print axioms Tight.Fair.point_le_four
#print axioms Tight.Fair.max_le_four
#print axioms Tight.Fair.chord
#print axioms Tight.Fair.mean_chord
