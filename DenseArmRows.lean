import DenseArmDR
import DenseArmIdentity

/-! Each price is computed once on the diagonal, independently of T and b.
The same prices work for both arms and both neighboring secants. -/
noncomputable section
namespace Tight.FiniteLP.Stage
open Finset Tight.Sampling Tight.Compare Tight.LocalMoves Tight.DenseArm Mesh
variable {n : ℕ} {Ω : Type} [Fintype Ω] (s : Stage) (u : Point (Fin n))
  (a : State (Fin n) (s.Color n)) (T : Finset (Fin n))
  {f : Finset (Fin n) → ℝ} {V : ℝ} {μ : Ω → ℝ}
  {Y : (Fin n → ℝ) → Ω → Finset (Fin n)} {P : Finset (Fin n) → Prop}
  {test : Finset (Fin n) → Bool} {j : Fin s.g.d} {b : Bool}

def nodeOrder (j : Fin s.g.d) : List (Fin n) :=
  (List.finRange n).filter (fun i => decide (i ∈ s.armSet u j))

lemma nodeOrder_nodup (j : Fin s.g.d) : (s.nodeOrder u j).Nodup :=
  (List.nodup_finRange n).filter _

lemma nodeOrder_full (j : Fin s.g.d) : (s.nodeOrder u j).toFinset = s.armSet u j := by
  ext i
  simp [nodeOrder]

def nodePrice (f : Finset (Fin n) → ℝ) (μ : Ω → ℝ)
    (Y : (Fin n → ℝ) → Ω → Finset (Fin n)) (j : s.g.Dense) : Fin n → ℝ :=
  DenseArm.scaled (s.armChain u a (s.colorProb j.1) f μ Y (s.nodeRate u ∅ j.1.val) (s.armSet u j.2))
    (s.γ:ℝ) (s.nodeOrder u j.2)

lemma nodePrice_support (f : Finset (Fin n) → ℝ) (μ : Ω → ℝ)
    (Y : (Fin n → ℝ) → Ω → Finset (Fin n)) (j : s.g.Dense) (i : Fin n)
    (hi : i ∉ s.armSet u j.2) : s.nodePrice u a f μ Y j i = 0 :=
  s.scaled_support u j.2 (s.nodeOrder_full u j.2) _ i hi

lemma nodeReady (M : Packing.Independent P) (ht : ∀ A, test A = true ↔ P A)
    (hw : s.res u P a.W) (hf : Submodular f) (hn : ∀ U, 0 ≤ f U)
    (ho : ∀ U, P U → f U ≤ V) (hμ : ∀ o, 0 ≤ μ o)
    (hy : ArmNested (s.nodeAllowed u) Y) (happ : ∀ x, s.nodeAllowed u x → s.ArmApprox μ Y x)
    (X : s.g.Diag) (j : Fin s.g.d) :
    s.armReady (s.armMean u a (s.colorProb X) f) (s.nodeRate u T X.val)
      (s.armChain u a (s.colorProb X) f μ Y (s.nodeRate u ∅ X.val) (s.armSet u j))
      (s.nodeOrder u j) V := by
  rw [s.nodeRate_diag u T X]
  apply s.armChain_ready u a M ht hw hf hn ho
    (by exact_mod_cast s.color_range X)
    (div_le_div_of_nonneg_right (s.time_upper X) s.Mq.le) hμ hy _ happ
    (s.nodeRate_prob u ∅ X.val) (s.nodeRate_interior u ∅ X.val j)
    (s.nodeOrder_nodup u j) (s.nodeOrder_full u j)
  intro U hU
  exact s.nodeRate_boost u ∅ X.val (fun i hi => ((s.arm_mem u j i).mp (hU hi)).1)

theorem node_lower (M : Packing.Independent P) (ht : ∀ A, test A = true ↔ P A)
    (hw : s.res u P a.W) (hf : Submodular f) (hn : ∀ U, 0 ≤ f U)
    (ho : ∀ U, P U → f U ≤ V) (hμ : ∀ o, 0 ≤ μ o)
    (hy : ArmNested (s.nodeAllowed u) Y) (happ : ∀ x, s.nodeAllowed u x → s.ArmApprox μ Y x)
    (X : s.g.Diag) (he : s.g.edge X.val (some (j,b))) :
    let F := fun x => s.armEval u a (s.colorProb X) f μ Y (s.nodeRate u T x)
    (F (s.g.step X.val (some (j,b))) - F X.val)/s.g.h ≤
      (∑ i ∈ s.nodeArm u T j b, s.nodePrice u a f μ Y (X,j) i) + (s.g.kpass s.η:ℝ)*V := by
  have h := s.nodeReady u a T M ht hw hf hn ho hμ hy happ X j
  have hs : s.nodeArm u T j b ⊆ (s.nodeOrder u j).toFinset := by
    rw [s.nodeOrder_full]
    exact s.nodeArm_sub u T j b
  have hb := s.nodeRate_prob u T (s.g.step X.val (some (j,b)))
  have hc := s.arm_close u a M ht hw hf hn ho (r := s.colorProb X)
    (by exact_mod_cast s.color_range X)
    (div_le_div_of_nonneg_right (s.time_upper X) s.Mq.le) hb
    (happ _ (s.nodeRate_allowed u T _))
  rw [s.nodeRate_step u T he] at hb hc
  have hr := s.arm_lower h ((hn _).trans (ho _ M.empty)) hs hb hc
  rw [s.arm_zero,s.nodeRate_diag u T X] at hr
  dsimp only
  rw [s.nodeRate_step u T he,s.nodeRate_diag u T X]
  exact hr

theorem node_upper (M : Packing.Independent P) (ht : ∀ A, test A = true ↔ P A)
    (hw : s.res u P a.W) (hf : Submodular f) (hn : ∀ U, 0 ≤ f U)
    (ho : ∀ U, P U → f U ≤ V) (hμ : ∀ o, 0 ≤ μ o)
    (hy : ArmNested (s.nodeAllowed u) Y) (happ : ∀ x, s.nodeAllowed u x → s.ArmApprox μ Y x)
    (X : s.g.Diag) (hp : 0 < (X.val (some (j,b))).val) :
    let F := fun x => s.armEval u a (s.colorProb X) f μ Y (s.nodeRate u T x)
    (∑ i ∈ s.nodeArm u T j b, s.nodePrice u a f μ Y (X,j) i) ≤
      (F X.val - F (s.g.prev X.val (some (j,b))))/s.g.h + (s.g.kpass s.η:ℝ)*V := by
  have h := s.nodeReady u a T M ht hw hf hn ho hμ hy happ X j
  have hs : s.nodeArm u T j b ⊆ (s.nodeOrder u j).toFinset := by
    rw [s.nodeOrder_full]
    exact s.nodeArm_sub u T j b
  have hb := s.nodeRate_prob u T (s.g.prev X.val (some (j,b)))
  have hc := s.arm_close u a M ht hw hf hn ho (r := s.colorProb X)
    (by exact_mod_cast s.color_range X)
    (div_le_div_of_nonneg_right (s.time_upper X) s.Mq.le) hb
    (happ _ (s.nodeRate_allowed u T _))
  rw [s.nodeRate_prev u T hp] at hb hc
  have hr := s.arm_upper h ((hn _).trans (ho _ M.empty)) hs hb hc
  rw [s.arm_zero,s.nodeRate_diag u T X] at hr
  dsimp only
  rw [s.nodeRate_prev u T hp,s.nodeRate_diag u T X]
  exact hr

end Tight.FiniteLP.Stage
#print axioms Tight.FiniteLP.Stage.nodePrice_support
#print axioms Tight.FiniteLP.Stage.node_lower
#print axioms Tight.FiniteLP.Stage.node_upper
