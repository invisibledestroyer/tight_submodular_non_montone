import GridChart

/-! The real LP optimum, the three smoothing integrals, the new arm, and
the two padding scales, assembled before choosing the new rational density. -/
noncomputable section
namespace Tight.FiniteLP.Mesh
open Tight.Lift Tight.Saturation
open scoped ContDiff

structure Recipe (g : Mesh) where
  μ : ℝ
  η : ℝ
  σ : ℝ
  B : ℝ
  κ : ℝ
  ε : ℝ
  E : ℝ
  K : ℝ
  τ : ℝ
  N : ℝ
  C : ℝ
  ρ : ℝ
  hμ : 0 < μ
  hp : μ ≤ g.minRate
  hb : 2 < B
  hk : 0 < κ
  ht : 0 < τ
  hr : 0 < ρ
  table : g.Ready μ η σ B κ ε E
  budget : PadBudget μ E K
  costs : g.CompactCosts η σ B κ N C

namespace Recipe
variable {g : Mesh} (S : Recipe g)

def base := g.baseG S.η S.σ S.B S.κ
def d₀ := damp S.B (g.Dsmooth S.η S.σ)
def ell := damp S.B (g.rawL S.η S.σ S.κ)
def gapL := S.ell - S.d₀
def arm (a : ℝ) := S.ρ * (1 - Real.exp (-(a/S.ρ)))
def V (x : X g.d) := S.base (g.rest x) + (x 0).1*S.d₀ (g.rest x) +
  S.arm (x 0).1*S.gapL (g.rest x)

def data (q : ℚ) (c₂ c₃ : ℝ) : Data g.d where
  p := g.addPair q
  G x := g.Gsmooth S.η S.σ (cut S.B (g.rest x))
  Y x := ψ S.B (x 0).2
  D := S.d₀ ∘ g.rest
  ell := S.ell ∘ g.rest
  N := S.N
  η := S.η
  L := g.L
  h := g.h
  σ := S.σ
  cp := 3/S.μ
  cpη := S.ε/(g.h+S.σ)
  K := S.K
  B := S.B
  τ := S.τ
  κ := S.κ
  μ := S.μ
  c₁ := S.C
  c₂ := c₂
  c₃ := c₃
  ρ := S.ρ

lemma exact_V (q : ℚ) (c₂ c₃ : ℝ) : (S.data q c₂ c₃).V = S.V := rfl
lemma hB : 0 < S.B := by linarith only [S.hb]

lemma smooth_base : ContDiff ℝ ∞ S.base := S.table.smoothBase
lemma smooth_d₀ : ContDiff ℝ ∞ S.d₀ := damp_smooth S.B S.table.smoothD
lemma smooth_ell : ContDiff ℝ ∞ S.ell := damp_smooth S.B S.table.smoothL
lemma smooth_gap : ContDiff ℝ ∞ S.gapL := S.table.smoothGap
lemma smooth_arm : ContDiff ℝ ∞ S.arm := by unfold arm; fun_prop

lemma smooth_V : ContDiff ℝ ∞ S.V := by
  have ha : ContDiff ℝ ∞ (fun x : X g.d => (x 0).1) :=
    contDiff_fst.comp (contDiff_apply ℝ (ℝ × ℝ) 0)
  exact ((S.smooth_base.comp g.rest_smooth).add
    (ha.mul (S.smooth_d₀.comp g.rest_smooth))).add
    ((S.smooth_arm.comp ha).mul (S.smooth_gap.comp g.rest_smooth))

variable (q : ℚ) (c₂ c₃ : ℝ)

lemma values (x : X g.d) (hx : box (g.addPair q) x) :
    let A := S.data q c₂ c₃
    0 ≤ A.G x ∧ 0 ≤ A.Y x ∧ 0 ≤ A.D x ∧ A.D x ≤ A.ell x ∧ A.ell x ≤ A.N := by
  have hr := g.rest_box hx
  obtain ⟨hn,hl,_⟩ := S.table.d₀_ell S.hB S.hk _ hr
  exact ⟨S.table.nonneg false _,(ψ_range S.hB (hx 0).2.2.1).1,hn,hl,S.costs.bound _ hr⟩

lemma grid_error : (S.data q c₂ c₃).cpη * (g.h+S.σ) = S.ε :=
  div_mul_cancel₀ _ (add_pos g.h_pos S.table.scales.hs).ne'

lemma candidate (hq : (0:ℝ) < q) (hq' : (q:ℝ) < 1)
    (w : W g.d) (hw : feasible (g.addPair q) w) :
    let A := S.data q c₂ c₃
    A.G (T A.p w) ≤ (1 + A.cp*A.η)*(g.alpha:ℝ) + A.cpη*(A.h+A.σ) ∧
    A.Y (T A.p w) ≤ 1 := by
  have hh := g.rest_feasible hq hq' hw
  have hz := (before S.hB (hh.2.1.trans (show 1 ≤ S.B by linarith only [S.hb]))).1
  have hcut : cut S.B (dup (g.offset q w)) = dup (g.offset q w) := by
    funext i
    cases i
    · exact hz
    rfl
  constructor
  · change g.Gsmooth S.η S.σ (cut S.B (g.rest (T (g.addPair q) w))) ≤
      (1+3/S.μ*S.η)*(g.alpha:ℝ) + (S.data q c₂ c₃).cpη*(g.h+S.σ)
    rw [g.rest_diagonal,hcut,S.grid_error]
    exact S.table.candidate _ hh
  change ψ S.B (g.rest (T (g.addPair q) w) none) ≤ 1
  rw [g.rest_diagonal]
  exact hz.le.trans hh.2.1

lemma witness_bound :
    let A := S.data q c₂ c₃
    (1-2*A.η)^2 * (1-2*A.η/A.L) ≤ A.G (witness g.d) + A.D (witness g.d) := by
  have hc : loc g.corner none = 0 := by simp [loc,corner]
  have hz := before S.hB S.hB.le
  have he : cut S.B (loc g.corner) = loc g.corner := by
    funext i
    cases i
    · simp [cut,hc,hz.1]
    rfl
  change (1-2*S.η)^2 * (1-2*S.η/(g.L:ℝ)) ≤
    g.Gsmooth S.η S.σ (cut S.B (g.rest (witness g.d))) + S.d₀ (g.rest (witness g.d))
  rw [g.rest_witness,d₀,damp,he,hc,hz.2,one_mul]
  have ht := S.table.scales.he
  have hu : 1 - 2*S.η/(g.L:ℝ) ≤ 1 := sub_le_self _ (by positivity)
  refine (mul_le_of_le_one_right (sq_nonneg _) hu).trans (S.table.witness.trans ?_)
  simp [Gsmooth,Dsmooth,diffTable]

end Recipe
end Tight.FiniteLP.Mesh
#print axioms Tight.FiniteLP.Mesh.Recipe.smooth_V
#print axioms Tight.FiniteLP.Mesh.Recipe.candidate
#print axioms Tight.FiniteLP.Mesh.Recipe.witness_bound
