import DetNodes

/-! Stability of the multilinear extension under bounded relative bias error.
The common lower vector splits a general perturbation into two comparable ones. -/
namespace Tight.Sampling
open Compare
variable {I : Type} [DecidableEq I] [Fintype I] {l : List I}
    {f : Finset I → ℝ} {x y : I → ℝ} {t a e : ℝ}

/-- Along a comparable displacement the loss is at most one factor 1-t. -/
theorem draw_near_ordered (hl : Full l) (hf : Submodular f) (hn : ∀ U, 0 ≤ f U)
    (hx : ProbVec x) (hy : ProbVec y) (ht : 0 ≤ t ∧ t ≤ 1)
    (hxy : ∀ i, (1-t)*x i ≤ y i ∧ y i ≤ x i + t*(1-x i)) (hc : x ≤ y ∨ y ≤ x) :
    (1-t)*draw l x f ≤ draw l y f := by
  rcases ht.1.eq_or_lt with h|hp
  · subst t
    have he : x = y := by
      funext i
      simpa using le_antisymm (show x i ≤ y i by simpa using (hxy i).1)
        (show y i ≤ x i by simpa using (hxy i).2)
    simp [he]
  let z := fun i => (y i - (1-t)*x i) / t
  have hz : ProbVec z := by
    intro i
    exact ⟨div_nonneg (sub_nonneg.mpr (hxy i).1) hp.le,
      (div_le_one hp).mpr (by linarith only [(hxy i).2])⟩
  have he (i : I) : y i = (1-t)*x i + t*z i := by
    simp only [z,mul_div_cancel₀ _ hp.ne']
    ring
  have hnz := mul_nonneg hp.le (draw_nonneg (l := l) hn hz)
  rcases hc with h|h
  · have hyz : y ≤ z := fun i => (le_div_iff₀ hp).mpr (by
      linarith only [mul_le_mul_of_nonneg_left (h i) (sub_nonneg.mpr ht.2)])
    exact (le_add_of_nonneg_right hnz).trans (LocalBound.chord hl hf hx hz hy h hyz ht he)
  have hzy : z ≤ y := fun i => (div_le_iff₀ hp).mpr (by
    linarith only [mul_le_mul_of_nonneg_left (h i) (sub_nonneg.mpr ht.2)])
  have ht' : 0 ≤ 1-t ∧ 1-t ≤ 1 := ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
  have hh := LocalBound.chord hl hf hz hx hy hzy h ht' (fun i => by
    rw [sub_sub_cancel,add_comm]
    exact he i)
  rw [sub_sub_cancel] at hh
  exact (le_add_of_nonneg_left hnz).trans hh

theorem draw_near (hl : Full l) (hf : Submodular f) (hn : ∀ U, 0 ≤ f U)
    (hx : ProbVec x) (hy : ProbVec y) (ht : 0 ≤ t ∧ t ≤ 1)
    (hxy : ∀ i, (1-t)*x i ≤ y i ∧ y i ≤ x i + t*(1-x i)) :
    (1-t)^2 * draw l x f ≤ draw l y f := by
  let w := fun i => min (x i) (y i)
  have hw : ProbVec w := fun i => ⟨le_min (hx i).1 (hy i).1,(min_le_left _ _).trans (hx i).2⟩
  have h₁ : (1-t)*draw l x f ≤ draw l w f := by
    apply draw_near_ordered hl hf hn hx hw ht _ (.inr (fun i => min_le_left _ _))
    exact fun i => ⟨le_min (mul_le_of_le_one_left (hx i).1 (sub_le_self 1 ht.1)) (hxy i).1,
      (min_le_left _ _).trans (le_add_of_nonneg_right
        (mul_nonneg ht.1 (sub_nonneg.mpr (hx i).2)))⟩
  have h₂ : (1-t)*draw l w f ≤ draw l y f := by
    apply draw_near_ordered hl hf hn hw hy ht _ (.inl (fun i => min_le_right _ _))
    intro i
    refine ⟨(mul_le_of_le_one_left (hw i).1 (sub_le_self 1 ht.1)).trans (min_le_right _ _),?_⟩
    rcases le_total (x i) (y i) with h|h
    · simpa only [w,min_eq_left h] using (hxy i).2
    simpa only [w,min_eq_right h] using
      le_add_of_nonneg_right (a := y i) (mul_nonneg ht.1 (sub_nonneg.mpr (hy i).2))
  rw [pow_two,mul_assoc]
  exact (mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr ht.2)).trans h₂

theorem draw_near_absolute (hl : Full l) (hf : Submodular f) (hn : ∀ U, 0 ≤ f U)
    (hx : ProbVec x) (hy : ProbVec y) (ha : 0 < a) (he : 0 ≤ e ∧ e ≤ a)
    (hfix : ∀ i, y i = x i ∨ a ≤ x i ∧ x i ≤ 1-a) (hxy : ∀ i, |y i - x i| ≤ e) :
    (1-e/a)^2 * draw l x f ≤ draw l y f := by
  have ht : 0 ≤ e/a ∧ e/a ≤ 1 := ⟨div_nonneg he.1 ha.le,(div_le_one ha).mpr he.2⟩
  apply draw_near hl hf hn hx hy ht
  intro i
  rcases hfix i with h|⟨h₁,h₂⟩
  · rw [h]
    exact ⟨mul_le_of_le_one_left (hx i).1 (sub_le_self _ ht.1),
      le_add_of_nonneg_right (mul_nonneg ht.1 (sub_nonneg.mpr (hx i).2))⟩
  have hlo := mul_le_mul_of_nonneg_left h₁ ht.1
  have hhi := mul_le_mul_of_nonneg_left (show a ≤ 1-x i by linarith only [h₂]) ht.1
  rw [div_mul_cancel₀ _ ha.ne'] at hlo hhi
  obtain ⟨hl,hu⟩ := abs_le.mp (hxy i)
  constructor <;> linarith only [hl,hu,hlo,hhi]

end Tight.Sampling

namespace Tight.FiniteLP.Stage
open Tight.Sampling Tight.Compare
variable (s : Stage) {n k : ℕ} (u : Point (Fin n)) {x y : Fin n → ℝ}
    {l : List (Fin n)} {f : Finset (Fin n) → ℝ}

lemma nodeAllowed_range (hx : s.nodeAllowed u x) (i : Fin n) :
    x i = 0 ∨ (s.a:ℝ)/2 ≤ x i ∧ x i ≤ 1-(s.a:ℝ)/2 := by
  have h := hx i
  split at h
  · obtain ⟨j,b,e⟩ := h
    rw [e]
    exact .inr (by exact_mod_cast s.nodeLevel_range j b)
  exact .inl h

lemma nodeAllowed_prob (hx : s.nodeAllowed u x) : ProbVec x := by
  have ha : (0:ℝ) < s.a := by exact_mod_cast s.a_range.1
  intro i
  rcases s.nodeAllowed_range u hx i with h|⟨hl,hu⟩
  · simp [h]
  constructor <;> linarith only [ha,hl,hu]

theorem nodeAllowed_near (hl : Full l) (hf : Submodular f) (hn : ∀ U, 0 ≤ f U)
    (hx : s.nodeAllowed u x) (hy : ProbVec y) (hb : (1:ℝ)/2^k ≤ (s.a:ℝ)/2)
    (hfix : ∀ i, x i = 0 → y i = 0) (hxy : ∀ i, |y i - x i| ≤ 1/2^k) :
    (1-(1/2^k)/((s.a:ℝ)/2))^2 * draw l x f ≤ draw l y f := by
  have ha : (0:ℝ) < s.a := by exact_mod_cast s.a_range.1
  apply draw_near_absolute hl hf hn (s.nodeAllowed_prob u hx) hy
    (half_pos ha) ⟨by positivity,hb⟩ _ hxy
  intro i
  exact (s.nodeAllowed_range u hx i).imp_left (fun h => (hfix i h).trans h.symm)

end Tight.FiniteLP.Stage
#print axioms Tight.Sampling.draw_near
#print axioms Tight.Sampling.draw_near_absolute
#print axioms Tight.FiniteLP.Stage.nodeAllowed_near
