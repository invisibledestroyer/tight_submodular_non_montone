import StagePacked
import StagePrices
import LocalBoundDetach

/-! For the uniform bound only sparse colors need to be detached. We fix
the dense outcome first, which also covers every shifted dense bias. -/
noncomputable section
namespace Tight.FiniteLP.Stage
open Finset Tight.Sampling Tight.SearchBound Tight.LocalMoves Tight.Greedy
variable {n : ℕ} {A : Type} [Fintype A] (s : Stage) (u : Point (Fin n))
    {P : Finset (Fin n) → Prop} {test : Finset (Fin n) → Bool}
    {f : Finset (Fin n) → ℝ} {V : ℝ} (a : State (Fin n) (s.Color n))

def detProb (D : Finset (Fin n)) (r : ℚ) (i : Fin n) : ℚ :=
  if i ∈ D then 1 else if i ∈ a.W then r else 0

lemma scale_det (hw : a.W ⊆ s.sparseSet u) {D : Finset (Fin n)}
    (hd : ∀ i ∈ D, s.dense (u.x i)) {r : ℚ} (hr : 0 ≤ r ∧ r ≤ 1)
    (hu : r ≤ (s.g.L:ℚ)/s.M) (i : Fin n) :
    0 ≤ detProb s a D r i ∧ detProb s a D r i ≤ 1 ∧
    detProb s a D r i ≤ (s.g.Kpass - 1) * s.packedRate u a.W i := by
  unfold detProb packedRate
  by_cases h : i ∈ D
  · simp only [if_pos h,if_pos (hd _ h)]
    exact ⟨zero_le_one,le_rfl,s.g.Kpass_dense _⟩
  rw [if_neg h]
  by_cases he : i ∈ a.W
  · have hi := s.exclusive (mem_filter.mp (hw he)).2
    rw [if_pos he,if_neg hi,if_pos he]
    refine ⟨hr.1,hr.2,hu.trans ?_⟩
    rw [← div_eq_mul_one_div]
    exact div_le_div_of_nonneg_right s.g.Kpass_L s.Mq.le
  simp only [if_neg he]
  exact ⟨le_rfl,zero_le_one,mul_nonneg (sub_nonneg.mpr s.K_one)
    (by split; exact (s.g.hp _).1.le; exact le_rfl)⟩

lemma sample_bound (M : Packing.Independent P) (ht : ∀ Y, test Y = true ↔ P Y)
    (hw : s.res u P a.W) (hf : Compare.Submodular f) (hn : ∀ U, 0 ≤ f U)
    (ho : ∀ U, P U → f U ≤ V) {D : Finset (Fin n)} (hd : ∀ i ∈ D, s.dense (u.x i))
    {r : ℚ} (hr : 0 ≤ r ∧ r ≤ 1) (hu : r ≤ (s.g.L:ℚ)/s.M) :
    draw (s.colorList n) (fun _ => (r:ℝ)) (LocalBound.payoff f D a.W a.c) ≤
      ((s.g.Kpass:ℝ)-1)*V := by
  let l := List.finRange n
  have hl : Full l := ⟨List.nodup_finRange _,fun i => List.mem_finRange i⟩
  have h := s.scale_det u a hw.1 hd hr hu
  let z := detProb s a D r
  let K := s.g.Kpass-1
  have hK : 1 ≤ K := le_trans (show (1:ℚ) ≤ s.g.L by
    exact_mod_cast (show 1 ≤ s.g.L by have := s.g.hL; omega)) s.g.Kpass_L
  have hp := zero_lt_one.trans_le hK
  let y := fun i => z i / K
  have hy (i) : 0 ≤ y i ∧ y i ≤ (s.packedPoint u a.W).x i := by
    refine ⟨div_nonneg (h i).1 hp.le,(div_le_iff₀ hp).mpr ?_⟩
    rw [mul_comm]
    exact (h i).2.2
  have hz : ProbVec (fun i => (z i:ℝ)) := fun i => by
    dsimp only [z]
    exact_mod_cast And.intro (h i).1 (h i).2.1
  have hy' : ProbVec (fun i => (y i:ℝ)) := fun i => by
    dsimp only
    exact_mod_cast And.intro (hy i).1 ((hy i).2.trans ((s.packedPoint u a.W).hi i))
  have he (i) : (z i:ℝ) = (K:ℝ) * (y i:ℝ) := by
    rw [show y i = z i / K from rfl,Rat.cast_div,mul_div_cancel₀ _ (by exact_mod_cast hp.ne')]
  have hd' := LocalBound.detach_all (s.fullColors n) hl hf D a.W a.c
    (r := (r:ℝ)) (by exact_mod_cast hr)
  have he' : (fun i => if i ∈ D then (1:ℝ) else if i ∈ a.W then r else 0) =
      fun i => (z i:ℝ) := by
    funext i
    simp [z,detProb,apply_ite Rat.cast]
  rw [he'] at hd'
  have hb := s.packed_bounded u M ht hw hl hf ho y hy
  have hc := (draw_scale hl hf hn hz hy' (by exact_mod_cast hK) he).trans
    (mul_le_mul_of_nonneg_left hb (by exact_mod_cast hp.le))
  simpa only [K,Rat.cast_sub,Rat.cast_one] using hd'.trans hc

lemma table_bound (d : DenseList s u A) (M : Packing.Independent P)
    (ht : ∀ Y, test Y = true ↔ P Y) (hw : s.res u P a.W)
    (hf : Compare.Submodular f) (hn : ∀ U, 0 ≤ f U) (ho : ∀ U, P U → f U ≤ V) :
    (s.table u d).law.Φ f a ≤ (s.g.Rpass s.η:ℝ)*s.g.Kpass*V := by
  have hv := (hn _).trans (ho _ M.empty)
  rw [mul_assoc]
  apply s.table_le_const u d _ (mul_nonneg (by exact_mod_cast s.g.Kpass_pos.le) hv)
  intro X j
  have hr : 0 ≤ s.colorProb X ∧ s.colorProb X ≤ 1 := by exact_mod_cast s.color_range X
  have hu : s.colorProb X ≤ (s.g.L:ℚ)/s.M :=
    div_le_div_of_nonneg_right (s.time_upper X) s.Mq.le
  have h := s.sample_bound u a M ht hw hf hn ho (d.dense X j) hr hu
  rw [← product_law (s.fullColors n).1] at h
  simp only [s.mass_eq]
  exact h.trans (mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) hv)

end Tight.FiniteLP.Stage
#print axioms Tight.FiniteLP.Stage.table_bound
