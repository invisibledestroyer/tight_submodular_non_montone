import GridVariation

noncomputable section
namespace Tight.FiniteLP.Mesh
open Tight.Lift Tight.Saturation Set
open scoped ContDiff

variable (g : Mesh)

def faceParam (B : ℝ) (w : W g.d) : g.Shared
  | none => ψ B (w 0)
  | some j => w j.succ

def frozen (B : ℝ) (w : W g.d) : g.Shared
  | none => 3*B/2
  | some j => w j.succ

lemma cut_offset (B : ℝ) (w : W g.d) :
    cut B (g.rest (g.point 0 w)) = dup (g.faceParam B w) := by
  rw [g.rest_point]
  funext i
  rcases i with _|⟨j,b⟩ <;> simp [cut,dup,offset,faceParam]

lemma cut_frozen {B : ℝ} (hB : 0 < B) (t : ℝ) (w : W g.d) (ht : 2*B ≤ (1-t)*w 0) :
    cut B (g.rest (g.point t w)) = dup (g.frozen B w) := by
  rw [g.rest_point]
  funext i
  rcases i with _|⟨j,b⟩ <;> simp [cut,dup,offset,frozen,(after hB ht).1]

namespace Recipe
variable {g} (S : Recipe g)

lemma part_base (i : g.Axis) (x : g.Space) : part S.base i x =
    transfer S.B i x * (part (g.Gsmooth S.η S.σ) i (cut S.B x) + S.κ*stepVec i none) := by
  rw [base,baseG,part_cut S.hB (addSlope_smooth S.κ S.table.smoothG),
    part_addSlope S.κ S.table.smoothG]

lemma dir_a_zero {x : X g.d} (hx : (x 0).1 = 0) :
    dir S.V (0,true) x = S.ell (g.rest x) := by
  rw [S.dir_a,hx,decay,gapL,Pi.sub_apply]
  simp

lemma dir_old_zero {x : X g.d} (hx : (x 0).1 = 0) (i : g.Axis) :
    dir S.V (g.oldAxis i) x = part S.base i (g.rest x) := by
  rw [S.dir_old,hx,arm]
  simp

lemma part_damp_tail {x : g.Space} (hx : 2*S.B < x none) (i : g.Axis)
    {F : g.Space → ℝ} (hf : ContDiff ℝ ∞ F) :
    damp S.B F x = 0 ∧ part (damp S.B F) i x = 0 := by
  have hq := (off S.hB (show x none ∉ Icc S.B (2*S.B) from fun h => hx.not_ge h.2)).1
  rw [part_damp S.hB hf,damp,hq,(after S.hB hx.le).2]
  simp

lemma dir_a_tail {x : X g.d} (hx : 2*S.B < g.rest x none) : dir S.V (0,true) x = 0 := by
  have hd : S.d₀ (g.rest x) = 0 := (S.part_damp_tail hx none S.table.smoothD).1
  have hl : S.ell (g.rest x) = 0 := (S.part_damp_tail hx none S.table.smoothL).1
  rw [S.dir_a,gapL,Pi.sub_apply,hl,hd]
  ring

lemma dir_old_tail {x : X g.d} (hx : 2*S.B < g.rest x none) (i : g.Axis) :
    dir S.V (g.oldAxis i) x = part S.base i (g.rest x) := by
  have hd : part S.d₀ i (g.rest x) = 0 := (S.part_damp_tail hx i S.table.smoothD).2
  have hl : part S.ell i (g.rest x) = 0 := (S.part_damp_tail hx i S.table.smoothL).2
  rw [S.dir_old,gapL,part_sub S.smooth_ell S.smooth_d₀,hl,hd]
  ring

lemma sparse_tail (t : ℝ) (w : W g.d) (h : 2*S.B < (1-t)*w 0) :
    S.errorAt t w 0 = 0 := by
  have ht : 2*S.B < g.rest (g.point t w) none := by
    change 2*S.B < (g.point t w 0).2
    rwa [(g.point_zero t w).2]
  rw [S.sparse_error,S.dir_a_tail ht,S.dir_old_tail ht,S.part_base,transfer,if_pos rfl,
    (after S.hB ht.le).2,zero_mul,sub_zero]

lemma dense_at {t : ℝ} {w : W g.d} {v : g.Shared}
    (hd : ∀ i, dir S.V (g.oldAxis i) (g.point t w) = part S.base i (g.rest (g.point t w)))
    (he : cut S.B (g.rest (g.point t w)) = dup v) (j : Fin g.d) :
    S.errorAt t w j.succ = denseError S.η S.σ g.sol j v := by
  rw [S.dense_error,hd,hd,S.part_base,S.part_base,he]
  simp [transfer,stepVec,denseError,Gsmooth]

lemma dense_face (w : W g.d) (j : Fin g.d) :
    S.errorAt 0 w j.succ = denseError S.η S.σ g.sol j (g.faceParam S.B w) := by
  have h : (g.point 0 w 0).1 = 0 := by rw [(g.point_zero 0 w).1,zero_mul]
  exact S.dense_at (S.dir_old_zero h) (g.cut_offset S.B w) j

lemma dense_tail (t : ℝ) (w : W g.d) (h : 2*S.B < (1-t)*w 0) (j : Fin g.d) :
    S.errorAt t w j.succ = denseError S.η S.σ g.sol j (g.frozen S.B w) := by
  have ht : 2*S.B < g.rest (g.point t w) none := by
    change 2*S.B < (g.point t w 0).2
    rwa [(g.point_zero t w).2]
  exact S.dense_at (S.dir_old_tail ht) (g.cut_frozen S.hB _ _ h.le) j

end Recipe
end Tight.FiniteLP.Mesh
#print axioms Tight.FiniteLP.Mesh.Recipe.dense_face
#print axioms Tight.FiniteLP.Mesh.Recipe.sparse_tail
#print axioms Tight.FiniteLP.Mesh.Recipe.dense_tail
