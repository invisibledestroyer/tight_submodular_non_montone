import GridFirst

noncomputable section
namespace Tight.FiniteLP.Mesh
open Tight.Saturation Set
open scoped ContDiff

lemma finite_bound {ι X : Type} [Fintype ι] [TopologicalSpace X]
    {s : Set X} (hs : IsCompact s) (F : ι → X → ℝ) (hf : ∀ i, Continuous (F i)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i x, x ∈ s → |F i x| ≤ C := by
  classical
  choose c hc using fun i => hs.exists_bound_of_continuousOn (hf i).continuousOn
  refine ⟨∑ i, |c i|,Finset.sum_nonneg fun _ _ => abs_nonneg _,?_⟩
  intro i x hx
  rw [← Real.norm_eq_abs]
  exact (hc i x hx).trans ((le_abs_self _).trans
    (Finset.single_le_sum (f := fun j => |c j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)))

variable {g : Mesh} {η σ B κ μ ε E N C : ℝ} {x : g.Space}

def shortBox (g : Mesh) (B : ℝ) : Set g.Space :=
  Icc 0 (fun i => if i = none then 2*B else 1)

lemma mem_short (hx : extended x) (hb : x none ≤ 2*B) : x ∈ g.shortBox B := by
  constructor
  · rintro (_ | ⟨j,b⟩)
    · exact hx.1
    exact (hx.2 j b).1
  rintro (_ | ⟨j,b⟩)
  · exact hb
  exact (hx.2 j b).2

lemma p2_damp_zero {F : g.Space → ℝ} (hf : ContDiff ℝ ∞ F)
    (hB : 0 < B) (hx : 2*B < x none) (i j : g.Axis) :
    p2 (damp B F) i j x = 0 := by
  obtain ⟨hq,hr⟩ := off hB (show x none ∉ Icc B (2*B) from fun h => hx.not_ge h.2)
  rw [p2_damp hB hf,hq,hr,(after hB hx.le).2]
  ring

def armGap (g : Mesh) (η σ B κ : ℝ) :=
  damp B (g.rawL η σ κ) - damp B (g.Dsmooth η σ)

structure CompactCosts (g : Mesh) (η σ B κ N C : ℝ) : Prop where
  nn : 0 ≤ N ∧ 0 ≤ C
  bound : ∀ x, extended x → damp B (g.rawL η σ κ) x ≤ N
  second : ∀ x, extended x → ∀ i j, |p2 (g.armGap η σ B κ) i j x| ≤ C
  zero : ∀ x : g.Space, 2*B < x none → ∀ i j, p2 (g.armGap η σ B κ) i j x = 0

namespace Ready
variable (h : g.Ready μ η σ B κ ε E)
include h

lemma smoothGap : ContDiff ℝ ∞ (g.armGap η σ B κ) :=
  (damp_smooth B h.smoothL).sub (damp_smooth B h.smoothD)

lemma compact_costs (hB : 0 < B) : ∃ N C, g.CompactCosts η σ B κ N C := by
  have hs : IsCompact (g.shortBox B) := isCompact_Icc
  obtain ⟨N,hN⟩ := hs.exists_bound_of_continuousOn (damp_smooth B h.smoothL).continuous.continuousOn
  obtain ⟨C,hC,hc⟩ := finite_bound hs
    (fun p : g.Axis × g.Axis => p2 (g.armGap η σ B κ) p.1 p.2)
    (fun p => (p2_smooth h.smoothGap p.1 p.2).continuous)
  have hz (y : g.Space) (hy : 2*B < y none) (i j : g.Axis) :
      p2 (g.armGap η σ B κ) i j y = 0 := by
    rw [armGap,p2_sub (damp_smooth B h.smoothL) (damp_smooth B h.smoothD),
      p2_damp_zero h.smoothL hB hy,p2_damp_zero h.smoothD hB hy,sub_zero]
  refine ⟨|N|,C,⟨abs_nonneg _,hC⟩,?_,?_,hz⟩
  · intro y hy
    rcases le_total (y none) (2*B) with ht|ht
    · have hny := hN y (mem_short hy ht)
      rw [Real.norm_eq_abs] at hny
      exact (le_abs_self _).trans (hny.trans (le_abs_self N))
    rw [damp,(after hB ht).2,zero_mul]
    exact abs_nonneg _
  intro y hy i j
  rcases le_or_gt (y none) (2*B) with ht|ht
  · exact hc (i,j) y (mem_short hy ht)
  rw [hz y ht,abs_zero]
  exact hC

end Ready
end Tight.FiniteLP.Mesh
#print axioms Tight.FiniteLP.Mesh.Ready.compact_costs
