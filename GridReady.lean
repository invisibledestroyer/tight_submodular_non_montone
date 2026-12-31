import GridDiagonal
import GridSolve

/-! 将第 8 节的真实光滑表应用于有理 LP 求解器返回的赋值。 -/
noncomputable section
namespace Tight.FiniteLP.Mesh
open scoped ContDiff
variable (g : Mesh)

def sol : g.Var → ℝ := fun i => (g.opt i : ℝ)

lemma sol_feas : g.Feas g.sol := g.opt_feas
lemma sol_one : g.sol g.obj ≤ 1 := by
  change (g.alpha:ℝ) ≤ 1
  exact_mod_cast g.alpha_bounds.2

def region (B : ℝ) (x : g.Space) : Prop :=
  0 ≤ x none ∧ x none ≤ 3*B ∧ ∀ j b, 0 ≤ x (some (j,b)) ∧ x (some (j,b)) ≤ 1

def diagOK (w : g.Shared) : Prop :=
  0 ≤ w none ∧ w none ≤ 1 ∧ ∀ j, 0 ≤ w (some j) ∧ w (some j) ≤ g.p j

def Gsmooth (η σ : ℝ) := smoothTable η σ g.sol false
def Dsmooth (η σ : ℝ) := diffTable η σ g.sol

def reachEnd (η B : ℝ) := (1+η)*(3*B)+2*η+1

structure Ready (μ η σ B κ ε E : ℝ) : Prop where
  scales : Widths η σ
  smooth : ∀ k, ContDiff ℝ ∞ (smoothTable η σ g.sol k)
  smoothD : ContDiff ℝ ∞ (g.Dsmooth η σ)
  nonneg : ∀ k x, 0 ≤ smoothTable η σ g.sol k x
  hess : ∀ k x, g.region B x → ∀ i j,
    fderiv ℝ (fderiv ℝ (smoothTable η σ g.sol k)) x (stepVec i) (stepVec j) ≤ 0
  d_nn : ∀ x, 0 ≤ g.Dsmooth η σ x
  d_part : ∀ x i, part (g.Dsmooth η σ) i x ≤ 0
  d_est : ∀ x, g.region B x → g.Dsmooth η σ x ≤ E ∧
    (∀ j b, |part (g.Dsmooth η σ) (some (j,b)) x| ≤ E) ∧
    (B ≤ x none → |part (g.Dsmooth η σ) none x| ≤ E/B)
  candidate : ∀ w, g.diagOK w →
    g.Gsmooth η σ (dup w) ≤ (1+3/μ*η)*(g.alpha:ℝ)+ε
  witness : (1-2*η)^2 ≤ smoothTable η σ g.sol true (loc g.corner)
  positive_b : ∀ x, g.region B x → 0 ≤ part (g.Gsmooth η σ) none x + κ
  match_b : ∀ w, g.region B (dup w) →
    g.Dsmooth η σ (dup w) ≤ part (g.Gsmooth η σ) none (dup w) + κ/2
  dense : ∀ w, g.region B (dup w) → ∀ (j : Fin g.d) (l : List g.Param), l.length ≤ 2 →
    |djet l (denseError η σ g.sol j) w| ≤ ε

variable {g} {η σ B κ μ ε E : ℝ}

lemma region.inside {x : g.Space} (hx : g.region B x) (hl : 3*B ≤ g.L) : Inside x := by
  rintro (_ | ⟨j,b⟩)
  · refine ⟨hx.1,?_⟩
    rw [cap,Nat.cast_mul,mul_comm (g.L:ℝ)]
    exact mul_le_mul_of_nonneg_left (hx.2.1.trans hl) g.mpos.le
  exact ⟨(hx.2.2 j b).1,mul_le_of_le_one_right g.mpos.le (hx.2.2 j b).2⟩

lemma diagOK.region {w : g.Shared} (hw : g.diagOK w) (hb : 2 < B) : g.region B (dup w) :=
  ⟨hw.1,hw.2.1.trans (by linarith),fun j _ =>
    ⟨(hw.2.2 j).1,(hw.2.2 j).2.trans (g.plt j).le⟩⟩

lemma region.end_le {x : g.Space} (hx : g.region B x) (he : 0 < η) :
    (1+η)*x none + 2*η + 1 ≤ reachEnd η B :=
  add_le_add (add_le_add (mul_le_mul_of_nonneg_left hx.2.1 (by linarith)) le_rfl) le_rfl

def ControlD (d : ℕ) (η E : ℝ) : Prop :=
  ∀ g : Mesh, g.d = d → ∀ σ, Widths η σ → g.h ≤ η/2 →
    ∀ x : g.Space, Inside x → (1+η)*x none+2*η ≤ g.L →
      g.Dsmooth η σ x ≤ E ∧ (∀ j b, |part (g.Dsmooth η σ) (some (j,b)) x| ≤ E) ∧
      ∀ B : ℝ, 0 < B → B ≤ x none → |part (g.Dsmooth η σ) none x| ≤ E/B

lemma controlD (d : ℕ) (he : 0 < η) : ∃ E, 0 < E ∧ ControlD d η E := by
  obtain ⟨E,hE,h⟩ := D_bounds d he
  refine ⟨E,hE,?_⟩
  intro g hd σ hw hm x hx hb
  obtain ⟨⟨_,e⟩,f⟩ := h g hd σ hw hm g.sol g.sol_feas g.sol_one x hx hb
  exact ⟨e,f⟩

def ControlDiag (d : ℕ) (μ η A H : ℝ) : Prop :=
  ∀ g : Mesh, g.d = d → μ ≤ g.minRate → A ≤ g.L → g.h ≤ η/32 →
  ∀ σ, Widths η σ → ∀ w, Inside (dup w) → (1+η)*dup w none + 2*η + 1 ≤ A →
    g.Dsmooth η σ (dup w) - part (g.Gsmooth η σ) none (dup w) ≤ H*(g.h+σ) ∧
    ∀ (j : Fin g.d) (l : List g.Param), l.length ≤ 2 →
      |djet l (denseError η σ g.sol j) w| ≤ H*(g.h+σ)

lemma controlDiag (d : ℕ) (hμ : 0 < μ) (he : 0 < η) (hB : 2 < B) :
    ∃ H, 0 ≤ H ∧ ControlDiag d μ η (reachEnd η B) H := by
  have ha : 1 ≤ reachEnd η B := by unfold reachEnd; nlinarith
  obtain ⟨H,hH,h⟩ := diagonal_estimates d hμ he ha
  exact ⟨H,hH,fun g hd hp hl hm σ hw w hx hb =>
    h g hd hp hl hm σ hw g.sol g.sol_feas g.sol_one w hx hb⟩

end Tight.FiniteLP.Mesh
#print axioms Tight.FiniteLP.Mesh.controlD
#print axioms Tight.FiniteLP.Mesh.controlDiag
