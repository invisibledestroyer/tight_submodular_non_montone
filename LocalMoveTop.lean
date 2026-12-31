import StageUniform
import StagePrices
import ProductTop

/-! The deterministic endpoint correction from §6.5. -/
namespace Tight.FiniteLP.Stage
open Finset Tight.Sampling Tight.Compare Tight.LocalMoves
variable {n : ℕ} {A : Type} [Fintype A] (s : Stage) (u : Point (Fin n))
    (d : DenseList s u A) (f : Finset (Fin n) → ℝ)
    (a : State (Fin n) (s.Color n))

abbrev TopOutcomes (n : ℕ) (A : Type) := A × Finset (s.Color n)

def topSet (o : s.TopOutcomes n A) :=
  (s.table u d).query a (s.g.topDiag,o)

def topWeight (o : s.TopOutcomes n A) : ℚ :=
  d.prob s.g.topDiag o.1 * s.openMass s.g.topDiag o.2

noncomputable section

def topValue (U : Finset (Fin n)) :=
  ∑ o, (s.topWeight u d o:ℝ) * f (s.topSet u d a o ∪ U)

def kDet (U : Finset (Fin n)) :=
  (s.q:ℝ)*(s.topValue u d f a U - s.topValue u d f a ∅)

def piDet := gains (s.kDet u d f a) (s.ordered u (List.finRange n))

lemma topWeight_nn (o : s.TopOutcomes n A) : 0 ≤ (s.topWeight u d o:ℝ) := by
  rw [topWeight,Rat.cast_mul]
  exact mul_nonneg (by exact_mod_cast d.nn _ _) ((s.mass_prob _).1 _)

lemma kDet_eq (U : Finset (Fin n)) :
    s.kDet u d f a U = (s.q:ℝ) * ∑ j, (d.prob s.g.topDiag j:ℝ) *
      ∑ O, (s.openMass s.g.topDiag O:ℝ) *
      (f (LocalBound.sample (d.set s.g.topDiag j) a.W a.c O ∪ U) -
       f (LocalBound.sample (d.set s.g.topDiag j) a.W a.c O)) := by
  simp only [kDet,topValue,← sum_sub_distrib,Fintype.sum_prod_type,
    topSet,Table.query,table,LocalBound.sample,union_empty,
    topWeight,Rat.cast_mul,mul_sum,mul_sub,mul_assoc]

lemma kDet_submod (hf : Submodular f) : Submodular (s.kDet u d f a) := by
  have hs : Submodular (s.topValue u d f a) := by
    intro U V
    simp only [topValue,← sum_add_distrib,← mul_add]
    apply sum_le_sum
    intro o _
    apply mul_le_mul_of_nonneg_left _ (s.topWeight_nn u d o)
    let Z := s.topSet u d a o
    have hu : Z ∪ U ∪ (Z ∪ V) = Z ∪ (U ∪ V) := by
      ext i; simp only [mem_union]; tauto
    have hi : (Z ∪ U) ∩ (Z ∪ V) = Z ∪ (U ∩ V) := by
      ext i; simp only [mem_union,mem_inter]; tauto
    have h := hf (Z ∪ U) (Z ∪ V)
    rw [hu,hi] at h
    exact h
  intro U V
  unfold kDet
  rw [← mul_add,← mul_add]
  apply mul_le_mul_of_nonneg_left _ (show (0:ℝ) ≤ s.q by exact_mod_cast s.q_range.1.le)
  linarith only [hs U V]

variable {P : Finset (Fin n) → Prop} {test : Finset (Fin n) → Bool} {V : ℝ}
    (M : Packing.Independent P) (ht : ∀ Y, test Y = true ↔ P Y)
    (hw : s.res u P a.W) (hf : Submodular f) (hn : ∀ U, 0 ≤ f U)
    (ho : ∀ U, P U → f U ≤ V)

include M ht hw hf hn ho

lemma topValue_le :
    s.topValue u d f a ∅ ≤ ((s.g.Kpass:ℝ)-1)*V := by
  let X := s.g.topDiag
  have hr : 0 ≤ s.colorProb X ∧ s.colorProb X ≤ 1 := by exact_mod_cast s.color_range X
  have hu : s.colorProb X ≤ (s.g.L:ℚ)/s.M :=
    div_le_div_of_nonneg_right (s.time_upper X) s.Mq.le
  have hv (j : A) := s.sample_bound u a M ht hw hf hn ho (d.dense X j) hr hu
  simp_rw [← product_law (s.fullColors n).1 _] at hv
  simp only [topValue,Fintype.sum_prod_type,topWeight,Rat.cast_mul,union_empty,mul_assoc,
    ← mul_sum,s.mass_eq]
  refine (sum_le_sum (s := univ) (fun j _ => mul_le_mul_of_nonneg_left (hv j)
    (show (0:ℝ) ≤ d.prob X j by exact_mod_cast d.nn X j))).trans ?_
  rw [← sum_mul,← Rat.cast_sum,d.total,Rat.cast_one,one_mul]

lemma kDet_lower (U : Finset (Fin n)) :
    -((s.g.Kpass:ℝ)*V) ≤ s.kDet u d f a U := by
  have hv := (hn _).trans (ho _ M.empty)
  have h0 (S) : 0 ≤ s.topValue u d f a S :=
    sum_nonneg fun o _ => mul_nonneg (s.topWeight_nn u d o) (hn _)
  have h1 := s.topValue_le u d f a M ht hw hf hn ho
  have hq : (0:ℝ) ≤ s.q := by exact_mod_cast s.q_range.1.le
  have hq' : (s.q:ℝ) ≤ 1 := by exact_mod_cast s.q_range.2.le
  unfold kDet
  linarith only [hv,h1,mul_nonneg hq (h0 U),mul_le_of_le_one_left (h0 ∅) hq']

theorem piDet_bounds (O : Finset (Fin n)) :
    (∑ i, s.piDet u d f a i * vertex O i) ≤ s.kDet u d f a (s.sparseSet u ∩ O) ∧
      -((s.g.kpass s.η:ℝ) * V) ≤ ∑ i, s.piDet u d f a i * u.real i := by
  have hv := (hn _).trans (ho _ M.empty)
  have hl : Full (List.finRange n) := ⟨List.nodup_finRange _,fun i => List.mem_finRange i⟩
  obtain ⟨hd,hm,hs⟩ := s.ordered_spec u _ hl
  have he : (s.ordered u (List.finRange n)).toFinset = s.sparseSet u := by
    ext i; simp [sparseSet,hm i]
  have hscale : (s.threshold:ℝ)*((s.g.Kpass:ℝ)*V) ≤ (s.g.kpass s.η:ℝ)*V := by
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hv
    have hk : s.threshold * s.g.Kpass ≤ s.g.kpass s.η := by
      rw [threshold,mul_comm,← div_eq_mul_one_div]
      exact s.K_small
    exact_mod_cast hk
  rw [← he]
  exact top_estimates (s.kDet_submod u d f a hf) (by simp [kDet])
    (gains_prefix _ hd) (fun _ h => gains_off _ h)
    (s.kDet_lower u d f a M ht hw hf hn ho)
    (by exact_mod_cast (show 0 ≤ s.threshold from div_nonneg zero_le_one s.Mq.le))
    (fun i hi => show 0 ≤ u.real i ∧ u.real i ≤ (s.threshold:ℝ) from by
      unfold Point.real
      exact_mod_cast And.intro (u.lo i) (show u.x i ≤ s.threshold from (hm i).mp hi))
    hs hscale O (o := vertex O) (fun _ => rfl)

end
end Tight.FiniteLP.Stage

#print axioms Tight.FiniteLP.Stage.kDet_eq
#print axioms Tight.FiniteLP.Stage.piDet_bounds
