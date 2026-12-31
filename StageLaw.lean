import StageSearch
import SearchTailColors
import LocalMoveQuery
import LocalBoundSlope

/-! Enumeration of the actual joint law and the objective in §6.4.
Support indices can have zero probability. -/
namespace Tight.FiniteLP.Stage
open Tight.Sampling Tight.SearchBound Tight.LocalMoves Finset
variable (s : Stage)

def colorTime (X : s.g.Diag) : ℚ := s.η + s.q * Mesh.coordQ X.val none
def colorProb (X : s.g.Diag) : ℚ := s.colorTime X / s.M
def potentialWeight (X : s.g.Diag) : ℚ :=
  s.q * s.g.mult (.inr (.inr (.inl X))) / s.colorTime X

lemma time_lower (X : s.g.Diag) : s.η ≤ s.colorTime X :=
  le_add_of_nonneg_right (mul_nonneg s.q_range.1.le (Mesh.coord_nn _ _))

lemma time_pos (X : s.g.Diag) : 0 < s.colorTime X := s.pos.trans_le (s.time_lower X)

lemma time_upper (X : s.g.Diag) : s.colorTime X ≤ s.g.L := by
  have hL : (1:ℚ) ≤ s.g.L := by exact_mod_cast (show 1 ≤ s.g.L by have := s.g.hL; omega)
  have h := mul_le_mul_of_nonneg_left (Mesh.coord_sparse X.val) s.q_range.1.le
  unfold colorTime q at *
  linarith only [h,mul_le_mul_of_nonneg_left hL s.pos.le]

lemma color_limits (X : s.g.Diag) :
    (s.η:ℝ)/s.M ≤ s.colorProb X ∧ (s.colorProb X:ℝ) ≤ s.g.nu s.η := by
  unfold colorProb
  constructor
  · exact_mod_cast div_le_div_of_nonneg_right (s.time_lower X) s.Mq.le
  exact_mod_cast (div_le_div_of_nonneg_right (s.time_upper X) s.Mq.le).trans s.M_ratio

lemma color_range (X : s.g.Diag) : 0 ≤ (s.colorProb X:ℝ) ∧ (s.colorProb X:ℝ) ≤ 1 := by
  refine ⟨?_,(s.color_limits X).2.trans (by linarith only [s.ν_small])⟩
  exact_mod_cast (show 0 ≤ s.colorProb X from div_nonneg (s.time_pos X).le s.Mq.le)

lemma weight_eq (X : s.g.Diag) :
    (s.potentialWeight X:ℝ) = s.q * s.g.weights.sparse X / s.colorTime X := by
  simp only [potentialWeight,Mesh.weights,Rat.cast_div,Rat.cast_mul]

lemma potential_nn (X : s.g.Diag) : 0 ≤ (s.potentialWeight X:ℝ) := by
  rw [s.weight_eq]
  exact div_nonneg (mul_nonneg (by exact_mod_cast s.q_range.1.le) (s.g.weights.sparse_nn X))
    (by exact_mod_cast (s.time_pos X).le)

lemma weight_sum : (∑ X, (s.potentialWeight X:ℝ)) ≤ s.g.Rpass s.η := by
  have hu (X : s.g.Diag) : (s.potentialWeight X:ℝ) ≤ s.g.weights.sparse X / s.η := by
    rw [s.weight_eq]
    apply le_trans (b := s.g.weights.sparse X / (s.colorTime X:ℝ))
    · exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (s.g.weights.sparse_nn X)
        (by exact_mod_cast s.q_range.2.le)) (by exact_mod_cast (s.time_pos X).le)
    exact div_le_div_of_nonneg_left (s.g.weights.sparse_nn X)
      (by exact_mod_cast s.pos) (by exact_mod_cast s.time_lower X)
  have hs : (∑ X, s.g.weights.sparse X) ≤ (s.g.B:ℝ) := by
    rw [← s.g.weights_budget,Compare.budget]
    have h₁ := sum_nonneg (s := univ) (fun j _ => s.g.weights.normal_nn j)
    have h₂ := sum_nonneg (s := univ) (fun j _ =>
      add_nonneg (s.g.weights.pos_nn j) (s.g.weights.neg_nn j))
    linarith only [h₁,h₂,s.g.weights.last_nn]
  refine (sum_le_sum (s := univ) (fun i _ => hu i)).trans ?_
  rw [← sum_div,Mesh.Rpass,Rat.cast_add,Rat.cast_one,Rat.cast_div]
  exact (div_le_div_of_nonneg_right hs (by exact_mod_cast s.pos.le)).trans
    (le_add_of_nonneg_left zero_le_one)

abbrev Color (n : ℕ) := Fin (s.searchColors n)
def colorList (n : ℕ) := List.finRange (s.searchColors n)
lemma fullColors (n : ℕ) : Full (s.colorList n) :=
  ⟨List.nodup_finRange _,fun i => List.mem_finRange i⟩

variable {n : ℕ}

def openMass (X : s.g.Diag) (O : Finset (s.Color n)) : ℚ :=
  ∏ k : s.Color n, if k ∈ O then s.colorProb X else 1 - s.colorProb X

lemma mass_eq (X : s.g.Diag) (O : Finset (s.Color n)) :
    (s.openMass X O:ℝ) = mass (s.colorList n) (fun _ => s.colorProb X) O := by
  have he : (s.colorList n).toFinset = univ := by
    ext i
    simp [colorList]
  simp [openMass,mass,he,apply_ite Rat.cast]

lemma mass_prob (X : s.g.Diag) :
    (∀ O : Finset (s.Color n), 0 ≤ (s.openMass X O:ℝ)) ∧
    ∑ O : Finset (s.Color n), (s.openMass X O:ℝ) = 1 := by
  simp_rw [s.mass_eq]
  exact product_probabilities (s.fullColors n).1 (fun _ => s.color_range X)

variable {A : Type} [Fintype A] (u : Point (Fin n))

/-- Only the support and elementary probability invariants are needed here.
The §5 approximation property is not used by the local search. -/
structure DenseList (s : Stage) {n : ℕ} (u : Point (Fin n)) (A : Type) [Fintype A] where
  prob : s.g.Diag → A → ℚ
  set : s.g.Diag → A → Finset (Fin n)
  nn : ∀ X a, 0 ≤ prob X a
  total : ∀ X, ∑ a, prob X a = 1
  dense : ∀ X a i, i ∈ set X a → s.dense (u.x i)

abbrev Outcomes (n : ℕ) (A : Type) := s.g.Diag × A × Finset (s.Color n)

def table (d : DenseList s u A) : Table (Fin n) (s.Color n) (s.Outcomes n A) where
  μ o := s.potentialWeight o.1 * d.prob o.1 o.2.1 * s.openMass o.1 o.2.2
  r o := s.colorProb o.1
  dense o := d.set o.1 o.2.1
  colors o := o.2.2

variable (d : DenseList s u A)

lemma table_disjoint (o : s.Outcomes n A) :
    Disjoint (s.sparseSet u) ((s.table u d).law.dense o) := by
  rw [disjoint_left]
  exact fun i hi hi' => s.exclusive (mem_filter.mp hi).2 (d.dense _ _ i hi')

lemma table_nn (o : s.Outcomes n A) : 0 ≤ (s.table u d).law.μ o := by
  simp only [Table.law,table,Rat.cast_mul]
  exact mul_nonneg (mul_nonneg (s.potential_nn _) (by exact_mod_cast d.nn _ _))
    ((s.mass_prob _).1 _)

lemma table_sum (v : s.Outcomes n A → ℝ) :
    avg (s.table u d).law.μ v =
      ∑ X, (s.potentialWeight X:ℝ) * ∑ a, (d.prob X a:ℝ) *
        ∑ O, (s.openMass X O:ℝ) * v (X,a,O) := by
  simp only [avg,Fintype.sum_prod_type,Table.law,table,Rat.cast_mul,mul_sum,mul_assoc]

lemma table_le_const (v : s.Outcomes n A → ℝ) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ X a, (∑ O, (s.openMass X O:ℝ) * v (X,a,O)) ≤ b) :
    avg (s.table u d).law.μ v ≤ (s.g.Rpass s.η:ℝ)*b := by
  rw [s.table_sum]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right s.weight_sum hb)
  rw [sum_mul]
  apply sum_le_sum
  intro X _
  apply mul_le_mul_of_nonneg_left _ (s.potential_nn X)
  refine (sum_le_sum (s := univ) (fun a _ => mul_le_mul_of_nonneg_left (h X a)
    (show (0:ℝ) ≤ d.prob X a by exact_mod_cast d.nn X a))).trans ?_
  rw [← sum_mul,← Rat.cast_sum,d.total,Rat.cast_one,one_mul]

lemma table_total : ∑ o, (s.table u d).law.μ o ≤ s.g.Rpass s.η := by
  have hv := s.table_le_const u d (fun _ => 1) zero_le_one (fun X _ => by
    simpa using (s.mass_prob (n := n) X).2.le)
  simpa [avg] using hv

lemma table_tail (hn : 0 < n) :
    let p := (s.table u d).law
    avg p.μ (fun o => bad (s.g.nu s.η) (p.r o) (LocalBound.fraction (p.colors o))) ≤
      (s.g.Rpass s.η:ℝ)*s.βsearch n := by
  have hb : 0 ≤ s.βsearch n := div_nonneg s.ν_nonneg
    (mul_nonneg (mul_nonneg (by norm_num) (zero_le_one.trans s.R_one)) (sq_nonneg _))
  apply s.table_le_const u d _ hb
  intro X a
  simp only [s.mass_eq,table,Table.law]
  exact s.search_tail n hn (s.fullColors n) (s.color_range X) (s.color_limits X).1

end Tight.FiniteLP.Stage
#print axioms Tight.FiniteLP.Stage.table_tail
#print axioms Tight.FiniteLP.Stage.table_total
