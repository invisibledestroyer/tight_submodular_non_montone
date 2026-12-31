import GridUniform
import GridKernel

/-! 三次平均。先做全维窄卷积，再沿对角线平移，最后平均稀疏方向的伸缩。
    窄卷积也微扰 b；留在 s 的支撑内即可。 -/
noncomputable section
namespace Tight.FiniteLP.Mesh
open scoped ContDiff
variable {g : Mesh} {x : g.Space} {η σ : ℝ} {F : g.Space → ℝ}

def clip (x : g.Space) : g.Space := fun i => max 0 (min (x i) (g.wall i))

lemma clip_inside (x : g.Space) : Inside (clip x) := by
  intro i
  refine ⟨le_max_left _ _,(le_div_iff₀' g.mpos).mp (max_le ?_ (min_le_right _ _))⟩
  exact div_nonneg (Nat.cast_nonneg _) g.mpos.le

lemma Inside.clip_eq (hx : Inside x) : clip x = x := by
  ext i
  exact (max_eq_right (show 0 ≤ min (x i) (g.wall i) from
    le_min (hx i).1 (div_nonneg (Nat.cast_nonneg _) g.mpos.le))).trans
      (min_eq_left ((le_div_iff₀' g.mpos).mpr (hx i).2))

def extend (F : g.Node → ℝ) : g.Space → ℝ := fun t => interp F (clip t)

lemma extend_cont (F : g.Node → ℝ) : Continuous (extend F) := by
  have hc : Continuous (clip (g := g)) := continuous_pi fun i =>
    continuous_const.max ((continuous_apply i).min continuous_const)
  exact (interp_cont F).comp_continuous hc clip_inside

abbrev Shared (g : Mesh) := Option (Fin g.d) → ℝ
abbrev Stretch := Unit → ℝ

def center (g : Mesh) (η : ℝ) : g.Shared
  | none => 3*η/2
  | some _ => η

def middle (η : ℝ) : Stretch := fun _ => 1+η/2

def addShared (x : g.Space) (u : g.Shared) : g.Space :=
  fun i => x i + u (i.map Prod.fst)

def scaled (η : ℝ) (x : g.Space) (θ : Stretch) : g.Space
  | none => θ () * x none
  | some j => (1-2*η) * x (some j)

def narrow (σ : ℝ) (F : g.Space → ℝ) (x : g.Space) :=
  Kernel.mean (0 : g.Space) (σ/2) fun v => F (x-v)

def alongPairs (η σ : ℝ) (F : g.Space → ℝ) (x : g.Space) :=
  Kernel.mean (g.center η) (η/4) fun u => narrow σ F (addShared x u)

def mollify (η σ : ℝ) (F : g.Space → ℝ) (x : g.Space) :=
  Kernel.mean (middle η) (η/2) fun θ => alongPairs η σ F (scaled η x θ)

lemma narrow_smooth (hs : 0 < σ) (hf : Continuous F) :
    ContDiff ℝ ∞ (narrow σ F) := Kernel.average_smooth _ (half_pos hs) hf

lemma shared_smooth (g : Mesh) :
    ContDiff ℝ ∞ (fun p : g.Space × g.Shared => addShared p.1 p.2) := by
  apply contDiff_pi.mpr
  intro i
  exact ((contDiff_apply ℝ ℝ i).comp contDiff_fst).add
    ((contDiff_apply ℝ ℝ (i.map Prod.fst)).comp contDiff_snd)

lemma scaled_smooth (g : Mesh) (η : ℝ) :
    ContDiff ℝ ∞ (fun p : g.Space × Stretch => scaled η p.1 p.2) := by
  apply contDiff_pi.mpr
  rintro (_ | j)
  · exact ((contDiff_apply ℝ ℝ ()).comp contDiff_snd).mul
      ((contDiff_apply ℝ ℝ none).comp contDiff_fst)
  exact contDiff_const.mul ((contDiff_apply ℝ ℝ (some j)).comp contDiff_fst)

lemma pairs_smooth (he : 0 < η) (hs : 0 < σ) (hf : Continuous F) :
    ContDiff ℝ ∞ (alongPairs η σ F) := by
  apply Kernel.mean_smooth (F := fun x u => narrow σ F (addShared x u))
    (g.center η) (show 0 < η/4 by positivity)
  exact (narrow_smooth hs hf).comp (shared_smooth g)

lemma mollify_smooth (he : 0 < η) (hs : 0 < σ) (hf : Continuous F) :
    ContDiff ℝ ∞ (mollify η σ F) := by
  apply Kernel.mean_smooth (F := fun x θ => alongPairs η σ F (scaled η x θ))
    (middle η) (half_pos he)
  exact (pairs_smooth he hs hf).comp (scaled_smooth g η)

def smoothTable (η σ : ℝ) (y : g.Var → ℝ) (k : Bool) : g.Space → ℝ :=
  mollify η σ (extend fun v => ev (g.U k v) y)

lemma smoothTable_contDiff (he : 0 < η) (hs : 0 < σ) (y : g.Var → ℝ) (k : Bool) :
    ContDiff ℝ ∞ (smoothTable η σ y k) := mollify_smooth he hs (extend_cont _)

def perturb (σ : ℝ) (θ : Stretch) (u : g.Shared) (v : g.Space) : g.Noise where
  θ := θ ()
  s := u none - v none
  u j := u (some j)
  v j b := -(v (some (j,b))) / σ

lemma perturb_eq (η : ℝ) (hs : 0 < σ) (θ : Stretch) (u : g.Shared) (v x : g.Space) :
    addShared (scaled η x θ) u - v = (perturb σ θ u v).arg η σ x := by
  ext i
  rcases i with _ | ⟨j,b⟩
  · simp [addShared,scaled,perturb,Noise.arg]; ring
  simp [addShared,scaled,perturb,Noise.arg,mul_div_cancel₀ _ hs.ne']
  <;> ring

lemma perturb_support (he : 0 < η) (he' : η < 1/8) (hs : 0 < σ) (hs' : σ ≤ η/4)
    {θ : Stretch} {u : g.Shared} {v : g.Space}
    (hθ : ∀ i, |θ i - middle η i| < η/2)
    (hu : ∀ i, |u i - g.center η i| < η/4)
    (hv : ∀ i, |v i - (0 : g.Space) i| < σ/2) :
    (perturb σ θ u v).Support η σ := by
  have hv' (i) : |v i| < σ/2 := by simpa using hv i
  refine ⟨he,he',hs.le,hs',?_,?_,?_,?_⟩
  · obtain ⟨h₁,h₂⟩ := abs_lt.mp (hθ ())
    simp only [middle] at h₁ h₂
    simp only [perturb]
    constructor <;> linarith
  · obtain ⟨h₁,h₂⟩ := abs_lt.mp (hu none)
    obtain ⟨h₃,h₄⟩ := abs_lt.mp (hv' none)
    simp only [center] at h₁ h₂
    simp only [perturb]
    constructor <;> linarith
  · intro j
    obtain ⟨h₁,h₂⟩ := abs_lt.mp (hu (some j))
    simp only [center] at h₁ h₂
    simp only [perturb]
    constructor <;> linarith
  intro j b
  simp only [perturb,abs_div,abs_neg,abs_of_pos hs,div_le_iff₀ hs,one_mul]
  exact (hv' _).le.trans (half_le_self hs.le)

end Tight.FiniteLP.Mesh
#print axioms Tight.FiniteLP.Mesh.smoothTable_contDiff
#print axioms Tight.FiniteLP.Mesh.perturb_eq
#print axioms Tight.FiniteLP.Mesh.perturb_support
