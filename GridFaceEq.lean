import GridFaces

noncomputable section
namespace Tight.Lift
open Filter Topology
lemma entry_local {d : ℕ} {f h : X d → ℝ} {x : X d} (he : f =ᶠ[𝓝 x] h)
    (i j : Axis d) : entry f x i j = entry h x i j := by
  unfold entry
  rw [(he.fderiv (𝕜 := ℝ)).fderiv_eq]

end Tight.Lift

namespace Tight.FiniteLP.Mesh
open Tight.Lift Tight.Saturation Filter Topology
open scoped ContDiff
variable (g : Mesh)

def chart (B : ℝ) (x : X g.d) := g.faceParam B (g.proj x)

lemma chart_smooth (B : ℝ) : ContDiff ℝ ∞ (g.chart B) := by
  apply contDiff_pi.mpr
  have hp : ContDiff ℝ ∞ g.proj := smooth_project _
  rintro (_|j)
  · exact (ψ_smooth B).comp ((contDiff_apply ℝ ℝ 0).comp hp)
  exact (contDiff_apply ℝ ℝ j.succ).comp hp

lemma chart_region {B : ℝ} (hB : 0 < B) {q : ℚ} {x : X g.d} (hx : box (g.addPair q) x) :
    g.region B (dup (g.chart B x)) := by
  obtain ⟨hr,hd⟩ := g.proj_range hx
  obtain ⟨ha,hb⟩ := ψ_range hB hr
  exact ⟨ha,hb.trans (by linarith),fun j _ => hd j⟩

lemma dup_cd : ContDiff ℝ ∞ (dup (g := g)) :=
  contDiff_pi.mpr fun i => contDiff_apply ℝ ℝ (i.map Prod.fst)

namespace Recipe
variable {g} (S : Recipe g)

def refCorr (x : X g.d) := ∑ j : Fin g.d, ((x j.succ).1-(x j.succ).2) *
  denseError S.η S.σ g.sol j (g.chart S.B x)

def Slack : Prop := ∀ w, g.region S.B (dup w) →
  g.Dsmooth S.η S.σ (dup w) < part (g.Gsmooth S.η S.σ) none (dup w) + S.κ/2

lemma sparse_face (x : X g.d) (h :
    g.Dsmooth S.η S.σ (dup (g.chart S.B x)) ≤
      part (g.Gsmooth S.η S.σ) none (dup (g.chart S.B x)) + S.κ/2) :
    S.errorAt 0 (g.proj x) 0 = 0 := by
  have ha : (g.point 0 (g.proj x) 0).1 = 0 := by rw [(g.point_zero _ _).1,zero_mul]
  rw [S.sparse_error,S.dir_a_zero ha,S.dir_old_zero ha,S.part_base,
    ell,damp,rawL,blend,g.cut_offset,transfer,if_pos rfl]
  apply sub_eq_zero.mpr
  simp only [stepVec,Pi.single_eq_same,mul_one]
  apply congrArg (P S.B (g.rest (g.point 0 (g.proj x)) none) * ·)
  apply join_eq S.hk
  exact h.trans (by unfold chart; linarith)

lemma local_face (hs : S.Slack) {q : ℚ} {x : X g.d} (hx : box (g.addPair q) x) :
    S.corr 0 =ᶠ[𝓝 x] S.refCorr := by
  have hc := g.dup_cd.comp (g.chart_smooth S.B)
  have hd := S.table.smoothD.continuous.comp hc.continuous
  have hg := (part_smooth S.table.smoothG none).continuous.comp hc.continuous
  have he := (hd.continuousAt (x := x)).eventually_lt
    ((hg.add continuous_const).continuousAt) (hs _ (g.chart_region S.hB hx))
  filter_upwards [he] with z hz
  rw [S.corr_sum,S.sparse_face z hz.le,mul_zero,zero_add]
  simp only [S.dense_face,refCorr,chart]

lemma local_tail {t : ℝ} (ht : t ≤ 1/4) {x : X g.d} (hx : 4*S.B < g.proj x 0) :
    S.corr t =ᶠ[𝓝 x] S.refCorr := by
  have hc : Continuous (fun z => g.proj z 0) :=
    (continuous_apply 0).comp (smooth_project (g.addPair 0)).continuous
  filter_upwards [hc.continuousAt (x := x) (lt_mem_nhds hx)] with y hy
  have hy' : 4*S.B < g.proj y 0 := hy
  have ht' : 2*S.B < (1-t)*g.proj y 0 := by
    have hn : 0 < g.proj y 0 := by linarith only [hy',S.hb]
    linarith only [mul_le_mul_of_nonneg_right ht hn.le,hy',hn]
  have hf : g.chart S.B y = g.frozen S.B (g.proj y) := by
    funext i
    cases i
    · exact (after S.hB (show 2*S.B ≤ g.proj y 0 by linarith only [hy',S.hb])).1
    rfl
  rw [S.corr_sum,S.sparse_tail t _ ht',mul_zero,zero_add]
  simp only [S.dense_tail t _ ht',refCorr,hf]

end Recipe
end Tight.FiniteLP.Mesh
#print axioms Tight.FiniteLP.Mesh.Recipe.local_face
#print axioms Tight.FiniteLP.Mesh.Recipe.local_tail
