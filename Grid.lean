import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Linarith

/-! Quantifiers in (3.2) and the adaptive choice of passes.
    The analytic lifting of a grid to a certificate is an explicit input. -/
namespace Tight.Grid
open Set

variable {State G : Type*}

structure Scheme (State G : Type*) where
  initial : State
  legal : ℚ → State → G → Prop
  next : ℚ → State → G → State
  lp : ℚ → State → G → ℝ

variable {d : Scheme State G} {C : ℝ} {scores : Set ℝ}

/-- The score may be arbitrarily close to the smooth witness ratio.
    No simultaneous choice of grids at every cutoff is requested. -/
def Lift (d : Scheme State G) (scores : Set ℝ) : Prop :=
  ∀ η : ℚ, 0 < (η : ℝ) → (η : ℝ) < 1/4 →
    ∀ c : State, ∀ δ : ℝ, 0 < δ → δ < 1/2 →
      ∃ g : G, d.legal η c g ∧ ∃ diag W : ℝ, diag ≤ d.lp η c g + δ ∧
        1 - δ ≤ W ∧ ∀ b : ℝ, diag < b * W → ∃ r ∈ scores, r < b

/-- Predicted lower bound t on every LP encountered along the list. -/
def Good (d : Scheme State G) (η : ℚ) (t : ℝ) : State → List G → Prop
  | _, [] => True
  | c, g :: gs => d.legal η c g ∧ t ≤ d.lp η c g ∧ Good d η t (d.next η c g) gs

lemma floor_of_witness (hinf : IsGLB scores C) {diag W : ℝ}
    (h : ∀ b : ℝ, diag < b * W → ∃ r ∈ scores, r < b) :
    C * W ≤ diag := by
  by_contra! hn
  obtain ⟨r, hr, hlt⟩ := h C hn
  exact (hinf.1 hr).not_gt hlt

theorem build_list (hC : 0 ≤ C) (h1 : C ≤ 1)
    (hinf : IsGLB scores C) (hw : Lift d scores)
    {η : ℚ} (hη : 0 < (η : ℝ)) (he : (η : ℝ) < 1/4) (c : State) (n : ℕ) :
    ∃ gs, gs.length = n ∧ Good d η (C - η) c gs := by
  induction n generalizing c with
  | zero => exact ⟨[], rfl, trivial⟩
  | succ n ih =>
    obtain ⟨g, hg, A, B, h2, h3, hwit⟩ :=
      hw η hη he c (η / 2) (by linarith) (by linarith)
    have h4 := floor_of_witness hinf hwit
    have hval : C - (η : ℝ) ≤ d.lp η c g := by
      linarith only [h4, h2, mul_le_mul_of_nonneg_left h3 hC,
        mul_le_mul_of_nonneg_right h1 hη.le]
    obtain ⟨gs, hlen, hgood⟩ := ih (d.next η c g)
    exact ⟨g :: gs, by simp [hlen], hg, hval, hgood⟩

def rounds (η : ℚ) : ℕ := ⌈1 / η⌉₊

theorem rounds_spec {η : ℚ} (hη : 0 < (η : ℝ)) :
    1 ≤ (η : ℝ) * rounds η := by
  have hη' : 0 < η := by exact_mod_cast hη
  have h : 1 ≤ η * (rounds η : ℚ) := by
    rw [mul_comm]
    exact (div_le_iff₀ hη').mp (Nat.le_ceil _)
  exact_mod_cast h

/-- The common advertised factor uses 8η of slack beyond the LP floor.
    The last η accommodates extraction from the infimum. -/
theorem prepare (hC : 0 < C) (h1 : C ≤ 1)
    (hinf : IsGLB scores C) (hw : Lift d scores) {ε : ℝ} (he : 0 < ε) :
    ∃ (η : ℚ) (gs : List G), 0 < (η : ℝ) ∧ (η : ℝ) < 1/4 ∧
      1 ≤ (η : ℝ) * gs.length ∧ gs.length = rounds η ∧
      Good d η (C - η) d.initial gs ∧ 0 ≤ C - (η : ℝ) ∧
      C - ε ≤ (C - (η : ℝ)) - 8*η := by
  obtain ⟨η, hη, hm⟩ := exists_rat_btwn
    (show (0:ℝ) < min (min C (ε/9)) (1/4) from
      lt_min (lt_min hC (by linarith)) (by norm_num))
  obtain ⟨hm',hl⟩ := lt_min_iff.mp hm
  obtain ⟨ha,hb⟩ := lt_min_iff.mp hm'
  obtain ⟨gs,hn,hg⟩ := build_list hC.le h1 hinf hw hη hl d.initial (rounds η)
  exact ⟨η,gs,hη,hl,by rw [hn]; exact rounds_spec hη,hn,hg,by linarith,by linarith⟩

theorem below {c : ℝ} (hinf : IsGLB scores C) (hc : C < c) : ∃ s ∈ scores, s < c := by
  by_contra! h
  exact hc.not_ge (hinf.2 (fun _ hs => h _ hs))

end Tight.Grid
