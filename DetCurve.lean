import DetDual
import LocalWitness

/-! Bounds for real color parameters obtained from finite rational laws.
In particular the growth estimate applies to the full open interval
between adjacent mesh points. -/
noncomputable section
namespace Tight.FiniteLP
open Tight.Sampling Tight.LocalBound Tight.LocalMoves Tight.Compare Finset

lemma on_rat_interval {g : ℝ → ℝ} {a b v : ℝ} (hc : Continuous g)
    (h : ∀ t : ℚ, a ≤ t → (t:ℝ) ≤ b → g t ≤ v) :
    ∀ t ∈ Set.Ioo a b, g t ≤ v := by
  intro t ht
  by_contra! h'
  obtain ⟨δ,hδ,hsub⟩ := Metric.isOpen_iff.mp
    ((isOpen_lt continuous_const hc).inter isOpen_Ioo) t
    (show t ∈ {x | v < g x} ∩ Set.Ioo a b from ⟨h',ht⟩)
  obtain ⟨q,hq,hu⟩ := exists_rat_btwn (show t < t + δ by linarith)
  have he : (q:ℝ) ∈ Metric.ball t δ := by
    rw [Metric.mem_ball,Real.dist_eq,abs_of_pos (sub_pos.mpr hq)]
    linarith
  obtain ⟨hl,hq'⟩ := hsub he
  exact (h q hq'.1.le hq'.2.le).not_gt hl

namespace Stage
variable {n : ℕ} {A : Type} [Fintype A] (s : Stage) (u : Point (Fin n))
    (a : State (Fin n) (s.Color n)) {f : Finset (Fin n) → ℝ}
    {V : ℝ} {P : Finset (Fin n) → Prop} {test : Finset (Fin n) → Bool}
    (M : Packing.Independent P) (ht : ∀ Y, test Y = true ↔ P Y)
    (hw : s.res u P a.W) (hf : Submodular f) (hn : ∀ U, 0 ≤ f U)
    (ho : ∀ U, P U → f U ≤ V)
    {μ : A → ℝ} (hm : ∀ j, 0 ≤ μ j) (hs : ∑ j, μ j = 1)
    {D : A → Finset (Fin n)} (hd : ∀ j i, i ∈ D j → s.dense (u.x i))

lemma time_bounds {t : ℝ} (hl : 0 ≤ t) (hu : t ≤ s.g.L) :
    0 ≤ (s.η:ℝ)+s.q*t ∧ (s.η:ℝ)+s.q*t ≤ s.g.L := by
  have hq : (0:ℝ) ≤ s.q := by exact_mod_cast s.q_range.1.le
  have he : (0:ℝ) ≤ s.η := by exact_mod_cast s.pos.le
  have hL : (1:ℝ) ≤ s.g.L := by exact_mod_cast (show 1 ≤ s.g.L by have := s.g.hL; omega)
  refine ⟨add_nonneg he (mul_nonneg hq hl),?_⟩
  have h := mul_le_mul_of_nonneg_left hu hq
  rw [q,Rat.cast_sub,Rat.cast_one] at h ⊢
  linarith only [h,mul_le_mul_of_nonneg_left hL he]

lemma L_lt_M : (s.g.L:ℝ) < s.M := by
  exact_mod_cast (show (s.g.L:ℚ) < s.M by linarith only [s.M_big,s.g.L_pos])

include M ht hw hf hn ho hm hs hd in
lemma curve_uniform :
    ∀ t ∈ Set.Ioo (0:ℝ) s.g.L, curve (s.colorList n) s.η s.q s.M
      (law f μ D a.W a.c) t ≤ (s.g.Kpass:ℝ)*V := by
  apply on_rat_interval (curve_diff (s.fullColors n) _ _ _ _).continuous
  intro t ht0 htL
  have h := s.time_bounds ht0 htL
  have h' : 0 ≤ s.η+s.q*t ∧ s.η+s.q*t ≤ s.g.L := by exact_mod_cast h
  have hr := div_nonneg h'.1 s.Mq.le
  have hlu := div_le_div_of_nonneg_right h'.2 s.Mq.le
  have h1 := (div_le_one s.Mq).mpr (h'.2.trans (by exact_mod_cast s.L_lt_M.le))
  have hv := (hn _).trans (ho _ M.empty)
  rw [curve,law_draw]
  have hb (j : A) := s.sample_bound u a M ht hw hf hn ho (hd j) ⟨hr,h1⟩ hlu
  push_cast at hb
  refine (sum_le_sum (s := univ) (fun j _ => mul_le_mul_of_nonneg_left (hb j) (hm j))).trans ?_
  rw [← sum_mul,hs,one_mul]
  exact mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) hv

include M ht hw hf hn ho hm hs hd in
theorem excess_mesh (T : Finset (Fin n)) {x y : ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ s.g.L) :
    let Δ := excess (s.colorList n) s.η s.q s.M (law f μ D a.W a.c) (added f μ D a.W a.c T)
    Δ y - Δ x ≤ (y-x) * ((s.g.kpass s.η:ℝ)*V) := by
  have hq : (0:ℝ) ≤ s.q := by exact_mod_cast s.q_range.1.le
  have hv := (hn _).trans (ho _ M.empty)
  refine difference_growth (s.fullColors n) hf hn hm D a.W a.c T hq
    (by exact_mod_cast s.M_pos) hxy (s.time_bounds hx (hxy.trans hy)).1
    ((s.time_bounds (hx.trans hxy) hy).2.trans_lt s.L_lt_M) ?_
  intro t ht'
  have hb := s.curve_uniform u a M ht hw hf hn ho hm hs hd t
    ⟨hx.trans_lt ht'.1,ht'.2.trans_le hy⟩
  have hq2 : (s.q:ℝ)^2 ≤ 1 := pow_le_one₀ hq (by exact_mod_cast s.q_range.2.le)
  have hk : (0:ℝ) ≤ s.g.kpass s.η := by exact_mod_cast (s.g.kpass_pos s.pos).le
  have hK : (0:ℝ) ≤ s.g.Kpass := by exact_mod_cast s.g.Kpass_pos.le
  have hsl : (s.g.Kpass:ℝ) ≤ (s.g.kpass s.η:ℝ)*((s.M:ℝ)-s.g.L) := by
    apply (div_le_iff₀ (sub_pos.mpr s.L_lt_M)).mp
    exact_mod_cast s.M_slack
  have ht'' := (s.time_bounds (hx.trans ht'.1.le) (ht'.2.le.trans hy)).2
  refine (mul_le_mul_of_nonneg_left hb (sq_nonneg _)).trans ?_
  refine (mul_le_of_le_one_left (mul_nonneg hK hv) hq2).trans ?_
  apply (mul_le_mul_of_nonneg_right hsl hv).trans
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left ht'' _) (mul_nonneg hk hv)

end Stage
end Tight.FiniteLP
#print axioms Tight.FiniteLP.Stage.excess_mesh
