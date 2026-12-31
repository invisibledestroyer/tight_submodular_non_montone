import GridJets
import Mathlib.Data.Set.Finite.List

/-! 在选择网格和 σ 之前统一选共享核所有指定阶数以下的平移常数。 -/
noncomputable section
namespace Tight.Kernel
open Set
variable {ι : Type} [Fintype ι] {K : Vec ι → ℝ}

lemma JumpCost.mono {C B : ℝ} (h : JumpCost K C) (he : C ≤ B) : JumpCost K B := by
  refine ⟨h.1.trans he,?_⟩
  intro S M hm hb s hs
  have hn := (abs_nonneg _).trans (hb 0)
  exact (h.2 _ _ hm hb s hs).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he hn) (norm_nonneg _))

variable [DecidableEq ι]

def derived : List ι → (Vec ι → ℝ) → Vec ι → ℝ
  | [], K => K
  | i::l, K => D (derived l K) (Pi.single i 1)

lemma derived_test (h : Test K) (l : List ι) : Test (derived l K) := by
  induction l with
  | nil => exact h
  | cons i l ih => exact ih.next _

lemma Test.all_cost (h : Test K) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ l : List ι, l.length ≤ n → JumpCost (derived l K) C := by
  choose C hc using fun l : List ι => (derived_test h l).reg.jump_cost
  obtain ⟨B,hB⟩ := ((List.finite_length_le ι n).image C).bddAbove
  refine ⟨max 0 B,le_max_left _ _,?_⟩
  intro l hl
  exact (hc l).mono ((hB (mem_image_of_mem C (show l ∈ {l : List ι | l.length ≤ n} from hl))).trans
    (le_max_right _ _))

end Tight.Kernel

namespace Tight.FiniteLP.Mesh
open Set
variable {g : Mesh} {η : ℝ}

lemma derived_eq (l : List g.Param) (K : g.Shared → ℝ) :
    differentiated l K = Kernel.derived l K := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [differentiated,Kernel.derived,ih]; rfl

def SharedCosts (d : ℕ) (η C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ g : Mesh, g.d = d → ∀ l : List g.Param, l.length ≤ 2 →
    Kernel.JumpCost (differentiated l (g.central η)) C

lemma shared_costs (d : ℕ) (he : 0 < η) : ∃ C : ℝ, SharedCosts d η C := by
  let c : Option (Fin d) → ℝ := fun i => match i with
    | none => 3*η/2
    | some _ => η
  have hk : Kernel.Test (Kernel.density c (η/4)) := ⟨Kernel.smooth _ _,Kernel.compact _ (by positivity)⟩
  obtain ⟨C,hp,hc⟩ := hk.all_cost 2
  refine ⟨C,hp,?_⟩
  intro g eg l hl
  subst d
  rw [derived_eq,central,show g.center η = c from by funext i; cases i <;> rfl]
  exact hc _ hl

lemma central_test (g : Mesh) (he : 0 < η) : Kernel.Test (g.central η) :=
  ⟨Kernel.smooth _ _,Kernel.compact _ (by positivity)⟩

lemma within_closed (g : Mesh) (η : ℝ) : IsClosed {u | g.withinShared η u} := by
  unfold withinShared
  rw [setOf_forall]
  exact isClosed_iInter fun j => isClosed_le
    (((continuous_apply j).sub continuous_const).abs) continuous_const

lemma local_differentiated (l : List g.Param) (he : 0 < η) :
    g.LocalKernel η (differentiated l (g.central η)) := by
  induction l with
  | nil => exact density_local g he
  | cons i l ih =>
    intro u hu
    have hk : tsupport (differentiated l (g.central η)) ⊆ {v | g.withinShared η v} :=
      closure_minimal (fun v hv => ih v hv) (within_closed g η)
    apply hk
    by_contra hn
    exact hu (by simp [differentiated,Kernel.D,fderiv_of_notMem_tsupport ℝ hn])

lemma coeff_bound (l : List g.Param) (he : 0 < η) (he' : η < 1/8) {θ : Stretch}
    (ht : 1 ≤ θ () ∧ θ () ≤ 1+η) : |coeff η l θ| ≤ (2:ℝ)^l.length := by
  induction l with
  | nil =>
    rw [coeff,List.length_nil,pow_zero,abs_of_nonneg (show 0 ≤ 1-2*η by linarith)]
    linarith
  | cons i l ih =>
    rw [coeff,List.length_cons,pow_succ,abs_mul]
    apply mul_le_mul ih _ (abs_nonneg _) (by positivity)
    cases i
    · rw [rate,abs_of_nonneg (by linarith only [ht.1] : 0 ≤ θ ())]
      linarith only [he',ht.2]
    rw [rate,abs_of_nonneg (by linarith : 0 ≤ 1-2*η)]
    linarith

end Tight.FiniteLP.Mesh
#print axioms Tight.FiniteLP.Mesh.shared_costs
#print axioms Tight.FiniteLP.Mesh.local_differentiated
