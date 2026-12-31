import GridSparse
import KernelShift

/-! 用全空间有界的连续反单调延拓计算差表的平均。 -/
noncomputable section
namespace Tight.Kernel
open MeasureTheory

variable {ι : Type} [Fintype ι] {c : Vec ι} {r : ℝ} {F G : Vec ι → ℝ}

def Cost (c : Vec ι) (r L : ℝ) : Prop :=
  0 ≤ L ∧ ∀ (F : Vec ι → ℝ) (M : ℝ), Continuous F → (∀ x, |F x| ≤ M) →
    ∀ s : Vec ι, ‖s‖ ≤ 1 →
      |mean c r (fun x => F (x+s)) - mean c r F| ≤ L * M * ‖s‖

lemma exists_cost (c : Vec ι) (hr : 0 < r) : ∃ L, Cost c r L := mean_shift c hr

lemma mean_drop {d : ℝ} (hr : 0 < r) (hf : Continuous F) (hg : Continuous G)
    (he : ∀ x, (∀ i, |x i - c i| < r) → F x - G x ≤ d) :
    mean c r F - mean c r G ≤ d := by
  have hh := mean_le (c := c) hr (hf.sub hg) (continuous_const (y := d)) he
  rw [mean_const _ hr] at hh
  unfold mean at *
  simp only [mul_sub] at hh
  rw [integral_sub (weighted c hr hf) (weighted c hr hg)] at hh
  exact hh

lemma mean_bound {M : ℝ} (hr : 0 < r) (hf : Continuous F) (hm : ∀ x, |F x| ≤ M) :
    |mean c r F| ≤ M := by
  have l := mean_le (c := c) hr continuous_const hf (fun x _ => (abs_le.mp (hm x)).1)
  have u := mean_le (c := c) hr hf continuous_const (fun x _ => (abs_le.mp (hm x)).2)
  rw [mean_const _ hr] at l u
  exact abs_le.mpr ⟨l,u⟩

end Tight.Kernel

namespace Tight.FiniteLP.Mesh
variable {g : Mesh} {x z : g.Space} {η σ M : ℝ} {F : g.Space → ℝ} {y : g.Var → ℝ}

def capped (η : ℝ) (y : g.Var → ℝ) : g.Space → ℝ :=
  fun t => min (extend (fun v => ev (g.D v) y) t) (2/η)

lemma capped_cont (η : ℝ) (y : g.Var → ℝ) : Continuous (capped η y) :=
  (extend_cont _).min continuous_const

lemma Feas.capped_bound (hy : g.Feas y) (he : 0 < η) (x : g.Space) :
    |capped η y x| ≤ 2/η := by
  have he' : 0 ≤ capped η y x := le_min (hy.interp_D_nonneg (clip_inside _)) (by positivity)
  rw [abs_of_nonneg he']
  exact min_le_right _ _

lemma Feas.capped_mono (hy : g.Feas y) (η : ℝ) : Antitone (capped η y) :=
  fun _ _ h => min_le_min (hy.interp_D (clip_inside _) (clip_inside _) (clip_mono h)) le_rfl

lemma Feas.capped_eq (hy : g.Feas y) (h : Widths η σ)
    (h1 : y g.obj ≤ 1) (hm : g.h ≤ η/2) (hx : 0 ≤ x none) :
    smoothTable η σ y true x - smoothTable η σ y false x = mollify η σ (capped η y) x := by
  rw [h.diff]
  apply le_antisymm
  · apply h.compare (extend_cont _) (capped_cont _ _)
    intro w hw
    have hb : η ≤ clip (w.arg η σ x) none := by
      apply le_trans _ (le_max_right _ _)
      apply le_min
      · exact le_add_of_nonneg_of_le (mul_nonneg (zero_le_one.trans hw.theta.1) hx) hw.bias.1
      rw [sparse_wall]
      have hL : (2:ℝ) ≤ g.L := by exact_mod_cast g.hL
      linarith only [hw.small,hL]
    exact le_min le_rfl (hy.D_uniform h1 (clip_inside _) h.he (by linarith only [h.he']) hm hb)
  exact h.compare (capped_cont _ _) (extend_cont _) fun _ _ => min_le_left _ _

lemma narrow_cont (hs : 0 < σ) (hf : Continuous F) (x : g.Space) :
    Continuous (fun u => narrow σ F (addShared x u)) :=
  (narrow_smooth hs hf).continuous.comp (contShared x)

lemma narrow_bound (hs : 0 < σ) (hf : Continuous F) (hb : ∀ t, |F t| ≤ M) (x : g.Space) :
    |narrow σ F x| ≤ M :=
  Kernel.mean_bound (half_pos hs) (hf.comp (continuous_const.sub continuous_id)) (fun _ => hb _)

lemma narrow_mono (hs : 0 < σ) (hf : Continuous F) (ha : Antitone F) :
    Antitone (narrow σ F) := by
  intro x z hx
  apply Kernel.mean_le (half_pos hs) (hf.comp (continuous_const.sub continuous_id))
    (hf.comp (continuous_const.sub continuous_id))
  intro u _
  exact ha (sub_le_sub hx le_rfl)

lemma Widths.pairs_bound (h : Widths η σ) (hf : Continuous F) (hb : ∀ t, |F t| ≤ M)
    (x : g.Space) : |alongPairs η σ F x| ≤ M :=
  Kernel.mean_bound (show 0 < η/4 by linarith only [h.he]) (narrow_cont h.hs hf x)
    (fun _ => narrow_bound h.hs hf hb _)

lemma Widths.pairs_mono (h : Widths η σ) (hf : Continuous F) (ha : Antitone F) :
    Antitone (alongPairs η σ F) := by
  intro x z hx
  apply Kernel.mean_le (show 0 < η/4 by linarith only [h.he]) (narrow_cont h.hs hf z) (narrow_cont h.hs hf x)
  intro u _
  exact narrow_mono h.hs hf ha (fun j => add_le_add (hx j) le_rfl)

end Tight.FiniteLP.Mesh
#print axioms Tight.FiniteLP.Mesh.Feas.capped_eq
#print axioms Tight.FiniteLP.Mesh.Widths.pairs_mono
