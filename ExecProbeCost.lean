import ExecDirection

namespace Tight.FiniteLP.Stage
open Tight.Exec Tight.Sampling Tight.Compare Finset
variable {I : Type} [DecidableEq I] (s : Stage) (u : Point I) (l : List I) (e : I)
    (E : Env I ℝ) (w : Rate) {B : ℝ} (hb : ∀ U, 0 ≤ E.value U ∧ E.value U ≤ B)

def probeCost (w : Rate) (n : ℕ) :=
  (Fintype.card s.g.Dense * (n*w.coin + (w.value+w.value)) +
    Fintype.card s.g.Diag * (n*w.coin + (w.value+w.value))) +
    (n*w.coin + (n*w.coin + (w.value+w.value)))

include hb
lemma dProbe_safe (j : s.g.Dense) : (s.dProbe u l e j).Safe E w
    (l.length*w.coin+(w.value+w.value)) (fun a => |a| ≤ B) := by
  have hB := (hb ∅).1.trans (hb ∅).2
  rw [dProbe]
  split
  · rename_i h
    have hu := s.keep_bounds h.1 (u.hi e)
    have hh := s.q_range.1.le.trans hu.1
    apply (Prog.safe_scale _ (marginal_safe l (s.probQ u j.1) E w hb e (s.base_box u j.1))).mono le_rfl
    intro a ha
    exact ha.trans (mul_le_of_le_one_left hB (by
      rw [abs_of_nonneg (by exact_mod_cast hh)]
      exact_mod_cast hu.2))
  simpa [Prog.Safe] using hB

lemma sProbe_safe (X : s.g.Diag) : (s.sProbe u l e X).Safe E w
    (l.length*w.coin+(w.value+w.value)) (fun a => |a| ≤ B) := by
  have hB := (hb ∅).1.trans (hb ∅).2
  rw [sProbe]
  split
  · apply (Prog.safe_scale _ (marginal_safe l (s.probQ u X) E w hb e (s.base_box u X))).mono le_rfl
    intro a ha
    exact ha.trans (mul_le_of_le_one_left hB (by
      rw [abs_of_nonneg (by exact_mod_cast s.ξ_pos.le)]
      exact_mod_cast s.ξ_le))
  simpa [Prog.Safe] using hB

lemma pProbe_safe : (s.pProbe u l e).Safe E w
    (l.length*w.coin+(l.length*w.coin+(w.value+w.value))) (fun a => |a| ≤ B) := by
  rw [pProbe]
  split
  · let c := cuts e ∅ (s.ordered u l)
    exact increment_safe l (s.raised u c.2) (s.raised u c.1) E w hb (s.up_range u c.2) (s.up_range u c.1)
  simpa [Prog.Safe] using (hb ∅).1.trans (hb ∅).2

omit hb in
lemma weight_bound :
    ((∑ j, |(s.dWeight j:ℝ)|) + (∑ X, |(s.sWeight X:ℝ)|)) + |(s.pWeight:ℝ)| ≤ s.g.B := by
  let μ := s.g.weights
  have hd (j) : |(s.dWeight j:ℝ)| ≤ μ.pos j + μ.neg j := by
    rw [dWeight,Rat.cast_sub]
    change |μ.neg j - μ.pos j| ≤ _
    rw [abs_le]
    constructor <;> linarith only [μ.pos_nn j,μ.neg_nn j]
  have hs (X) : |(s.sWeight X:ℝ)| = μ.sparse X := abs_of_nonneg (μ.sparse_nn X)
  have hp : |(s.pWeight:ℝ)| = μ.last := by
    rw [pWeight,Rat.cast_neg,abs_neg]
    exact abs_of_nonneg μ.last_nn
  simp only [hs,hp]
  rw [← s.g.weights_budget]
  change _ ≤ budget μ
  unfold budget
  have hn := sum_nonneg (s := univ) (fun j _ => μ.normal_nn j)
  linarith only [sum_le_sum (s := univ) (fun j _ => hd j),hn]

theorem probe_safe : (s.probe u l e).Safe E w (s.probeCost w l.length)
    (fun a => |a| ≤ (s.g.B:ℝ)*B) := by
  have hD := Prog.safe_sumAll (fun j =>
    Prog.safe_scale (s.dWeight j) (s.dProbe_safe u l e E w hb j))
  have hS := Prog.safe_sumAll (fun X =>
    Prog.safe_scale (s.sWeight X) (s.sProbe_safe u l e E w hb X))
  have hP := Prog.safe_scale s.pWeight (s.pProbe_safe u l e E w hb)
  apply (Prog.safe_plus (Prog.safe_plus hD hS) hP).mono le_rfl
  intro a ha
  rw [← sum_mul,← sum_mul,← add_mul,← add_mul] at ha
  exact ha.trans (mul_le_mul_of_nonneg_right s.weight_bound ((hb ∅).1.trans (hb ∅).2))

end Tight.FiniteLP.Stage
#print axioms Tight.FiniteLP.Stage.probe_safe
