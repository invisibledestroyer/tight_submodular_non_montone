import StageSigned
import DenseArmScale
import LocalMoveTop

/-! The thinning is purely for analysis. The table at each thinned set
can be averaged before applying the LP duality theorem. -/
noncomputable section
namespace Tight.FiniteLP
open Finset Compare Sampling
theorem ev_avg {V A : Type} [Fintype V] [Fintype A] (w : A → ℝ) (y : A → V → ℝ)
    (b : Form V) : ev b (fun i => ∑ t, w t * y t i) = ∑ t, w t * ev b (y t) := by
  simp only [ev,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => mul_left_comm _ _ _

namespace Stage
variable {n : ℕ} (s : Stage) (u : Point (Fin n)) (O : Finset (Fin n))

def thinVec (i : Fin n) : ℝ := s.label (u.x i) (decide (i ∈ O))
def thinWt := mass (List.finRange n) (s.thinVec u O)
def thin (T : Finset (Fin n)) := O.filter (fun i =>
  s.sparse (u.x i) ∨ (s.dense (u.x i) ∧ i ∈ T))

lemma thin_prob : (∀ T, 0 ≤ s.thinWt u O T) ∧ (∑ T, s.thinWt u O T) = 1 := by
  apply product_probabilities (List.nodup_finRange n)
  intro i
  unfold thinVec
  exact_mod_cast s.label_range (u.hi i) (decide (i ∈ O))

lemma thin_sparse (T : Finset (Fin n)) :
    s.thin u O T ∩ s.sparseSet u = O ∩ s.sparseSet u := by
  ext i
  simp only [thin,sparseSet,mem_inter,mem_filter,mem_univ,true_and]
  tauto

lemma thin_kept (T : Finset (Fin n)) :
    s.retained u (s.thin u O T) = s.thin u O T ∧ s.thin u O T ⊆ s.retained u O := by
  have h (i) (hi : i ∈ s.thin u O T) : ¬s.skip (u.x i) := by
    intro h'
    rcases (mem_filter.mp hi).2 with hs|⟨hd,_⟩
    · exact h'.1.not_ge hs
    exact h'.2.not_ge hd
  exact ⟨filter_true_of_mem h,fun i hi => mem_filter.mpr ⟨(mem_filter.mp hi).1,h i hi⟩⟩

lemma thin_dense (i : Fin n) (hd : s.dense (u.x i)) :
    marginal (s.thinWt u O) (s.thin u O) i =
      vertex O i * ((s.g.p (s.idx (u.x i)):ℝ) / u.real i) := by
  have hs : ¬s.sparse (u.x i) := fun h => s.exclusive h hd
  by_cases hi : i ∈ O
  · have h : marginal (s.thinWt u O) id i = s.thinVec u O i :=
      marginal_mean ⟨List.nodup_finRange n,fun x => List.mem_finRange x⟩ _ _
    simpa [marginal,thin,vertex,hi,hd,hs,thinVec,label,keep,Point.real] using h
  simp [marginal,thin,vertex,hi]

lemma thin_lower (f : Finset (Fin n) → ℝ) (hf : Submodular f) (hn : ∀ A, 0 ≤ f A) :
    (1-(s.η:ℝ))*f (s.retained u O) ≤
      ∑ T, s.thinWt u O T * f (s.thin u O T) := by
  obtain ⟨hp,hw⟩ := s.thin_prob u O
  apply witness_randomized hf hn hp hw _ _
    (by exact_mod_cast s.pos.le) (fun t => (s.thin_kept u O t).2)
  intro i hi
  obtain ⟨hO,hskip⟩ := mem_filter.mp hi
  rcases s.cases (u.x i) with hs|hh|hd
  · simp only [marginal,thin,mem_filter,hO,hs,true_or,true_and,if_true,hw]
    exact sub_le_self _ (by exact_mod_cast s.pos.le)
  · exact (hskip hh).elim
  rw [s.thin_dense u O i hd,vertex,if_pos hO,one_mul,Point.real]
  exact_mod_cast (s.keep_bounds hd (u.hi i)).1

lemma avg_witness (f : Finset (Fin n) → ℝ) (hf : Submodular f) (hn : ∀ A, 0 ≤ f A)
    (v : Finset (Fin n) → ℝ)
    (h : ∀ T, (1-3*(s.η:ℝ))*f (s.retained u T) ≤ v T) :
    (1-4*(s.η:ℝ))*f (s.retained u O) ≤ ∑ T, s.thinWt u O T * v (s.thin u O T) := by
  have hη : (s.η:ℝ) < 1/4 := by
    simpa using (Rat.cast_lt (K := ℝ)).mpr s.small
  have he := s.thin_lower u O f hf hn
  have hi : 1-4*(s.η:ℝ) ≤ (1-3*(s.η:ℝ))*(1-s.η) := by
    linarith only [sq_nonneg (s.η:ℝ)]
  apply (mul_le_mul_of_nonneg_right hi (hn _)).trans
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left he (by linarith only [hη])).trans ?_
  rw [mul_sum]
  apply sum_le_sum
  intro T _
  have hb := h (s.thin u O T)
  rw [(s.thin_kept u O T).1] at hb
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hb ((s.thin_prob u O).1 _)

def avgRows (y : Finset (Fin n) → s.g.Var → ℝ) (i : s.g.Var) :=
  ∑ T, s.thinWt u O T * y (s.thin u O T) i

lemma avg_const (v : Finset (Fin n) → ℝ) {b : ℝ} (h : ∀ T, v (s.thin u O T) = b) :
    (∑ T, s.thinWt u O T * v (s.thin u O T)) = b := by
  simp_rw [h,← sum_mul,(s.thin_prob u O).2,one_mul]

lemma avg_ordinary (y : Finset (Fin n) → s.g.Var → ℝ) {e : ℝ}
    (h : ∀ T, T ⊆ O → ∀ r, -e ≤ ev (s.g.normal r) (y T)) (r : s.g.Normal) :
    -e ≤ ev (s.g.normal r) (s.avgRows u O y) := by
  unfold avgRows
  rw [ev_avg (s.thinWt u O) (fun T => y (s.thin u O T))]
  refine le_trans (b := ∑ T, s.thinWt u O T * (-e)) ?_ ?_
  · rw [← sum_mul,(s.thin_prob u O).2,one_mul]
  exact sum_le_sum fun T _ => mul_le_mul_of_nonneg_left
    (h (s.thin u O T) (filter_subset _ _) r) ((s.thin_prob u O).1 T)

end Stage
end Tight.FiniteLP
#print axioms Tight.FiniteLP.Stage.avg_witness
#print axioms Tight.FiniteLP.Stage.avg_ordinary
