import Adaptive
import Submodular
import Exponent

/-! Exponential query lower bound from a flat certificate. The machines
    may be different for every public partition and size. All comparisons
    are on arbitrary oracles with exactly the same public constraint. -/
noncomputable section
namespace Tight.Hardness
open MeasureTheory Filter MatroidReview.Transcript Blocks Submodular

abbrev Query (I S : Type) (m : ℕ) := I → Fin m → Finset S
variable {I S : Type} [Fintype I] [Nonempty I] [Fintype S] [AddGroup S] [DecidableEq S]
  {m : ℕ} {c : ℝ}

def feasible (H : I → Finset S) (q : Query I S m) : Prop :=
  ∀ j, visible (q j) ≤ density (H j)

def valid (f : Query I S m → ℝ) : Prop := IsSubmodular f ∧ ∀ q, 0 ≤ f q

/-- Exact expected query count B(f), parameterized by the oracle.
All tapes use the same machine on every input oracle of this shape.
Public independence queries and computation are absorbed in the transition. -/
def Achieves (H : I → Finset S) (m : ℕ) (c : ℝ)
    (B : (Query I S m → ℝ) → ℝ) : Prop :=
  ∃ (M Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω),
    IsProbabilityMeasure μ ∧
    ∃ (step : Ω → M → Option (Sum (Query I S m) (Query I S m × (ℝ → M)))) (start : Ω → M),
    ∀ f : Query I S m → ℝ, valid f →
    ∃ cost value : Ω → ℝ, Integrable cost μ ∧ Integrable value μ ∧
      B f = (∫ ω, cost ω ∂μ) ∧
      (∀ᵐ ω ∂μ, ∃ qs out, Path (step ω) f (start ω) qs out ∧
        feasible H out.1 ∧ (qs.length : ℝ) = cost ω + 1 ∧ value ω = out.2) ∧
      ∀ q, feasible H q → c * f q ≤ ∫ ω, value ω ∂μ

/-- Input to the combinatorial part of Lemma 3. Both continuous functions
are DR. Their agreement has positive width, not just equality on a line. -/
structure Flat (I S : Type) [Fintype S] [DecidableEq S] where
  H : I → Finset S
  hH : ∀ j, (H j).Nonempty
  hC : ∀ j, ((H j)ᶜ).Nonempty
  J : (I → ℝ) → (I → ℝ) → ℝ
  ref : (I → ℝ) → ℝ
  dr : DR (Function.uncurry J)
  dr0 : DR ref
  U : ℝ
  diag : ℝ
  ζ : ℝ
  hU : 0 < U
  hdiag : 0 ≤ diag
  hζ : 0 < ζ
  hW : 0 < J 1 0
  bounds : ∀ u v, (∀ j, 0 ≤ u j ∧ u j ≤ 1) → (∀ j, 0 ≤ v j ∧ v j ≤ 1) →
    0 ≤ J u v ∧ J u v ≤ U
  nonneg : ∀ w, (∀ j, 0 ≤ w j ∧ w j ≤ 1) → 0 ≤ ref w
  maximum : ∀ w, (∀ j, 0 ≤ w j ∧ w j ≤ density (H j)) → ref w ≤ diag
  agree : ∀ u v, (∀ j, 0 ≤ u j ∧ u j ≤ 1) → (∀ j, 0 ≤ v j ∧ v j ≤ 1) →
    (∀ j, |u j - v j| < ζ) →
    J u v = ref (fun j => density (H j) * u j + (1-density (H j)) * v j)

namespace Flat
variable (F : Flat I S)
def score : ℝ := F.diag / F.J 1 0
def reference (m : ℕ) (q : Query I S m) := F.ref (fun j => visible (q j))
def secret (ω : Fin m → S) (q : Query I S m) :=
  F.J (fun j => part (F.H j) (q j) ω) (fun j => part (F.H j)ᶜ (q j) ω)
def chosen (ω : Fin m → S) : Query I S m := fun j => witness (F.H j) ω

omit [Fintype I] [Nonempty I] in
theorem chosen_spec (ω : Fin m → S) (hm : 0 < m) :
    feasible F.H (F.chosen ω) ∧ F.secret ω (F.chosen ω) = F.J 1 0 := by
  refine ⟨fun j => (visible_witness _ ω hm).le, ?_⟩
  unfold secret chosen
  congr 1
  · funext j
    exact part_witness _ ω hm (F.hH j)
  · funext j
    exact part_compl_witness _ ω

omit [Fintype I] [Nonempty I] in
theorem secret_bounds (hm : 0 < m) (ω : Fin m → S) (q : Query I S m) :
    0 ≤ F.secret ω q ∧ F.secret ω q ≤ F.U :=
  F.bounds _ _ (fun j => part_bounds _ _ ω hm (F.hH j))
    (fun j => part_bounds _ _ ω hm (F.hC j))

omit [Fintype I] [Nonempty I] in
theorem valid_reference (hm : 0 < m) : valid (F.reference m) :=
  ⟨public_submodular F.ref F.dr0 hm,
    fun q => F.nonneg _ (fun j => visible_bounds (q j) hm)⟩

omit [Fintype I] [Nonempty I] in
theorem valid_secret (hm : 0 < m) (ω : Fin m → S) : valid (F.secret ω) :=
  ⟨hidden_submodular F.H F.J F.dr hm F.hH F.hC ω, fun q => (F.secret_bounds hm ω q).1⟩

omit [Nonempty I] in
theorem disagreement (hm : 0 < m) (q : Query I S m) :
    ((Finset.univ.filter (fun ω => F.secret ω q ≠ F.reference m q)).card : ℝ) ≤
      (Fintype.card (Fin m → S) : ℝ) *
        (2 * (Fintype.card I : ℝ) * Real.exp (-(F.ζ^2/2) * m)) := by
  apply fixed_query F.H q F.hH F.hC hm F.hζ.le
  intro ω h
  refine (F.agree _ _ (fun j => part_bounds _ _ ω hm (F.hH j))
    (fun j => part_bounds _ _ ω hm (F.hC j)) h).trans ?_
  unfold reference
  congr 1
  funext j
  exact (visible_eq _ _ _ (F.hH j) (F.hC j)).symm

omit [Nonempty I] in
theorem transfer (hm : 0 < m) {B : (Query I S m → ℝ) → ℝ}
    (alg : Achieves F.H m c B) :
    c * F.J 1 0 ≤ F.diag + (B (F.reference m) + 1) *
      (2 * (Fintype.card I : ℝ) * Real.exp (-(F.ζ^2/2) * m)) * F.U := by
  obtain ⟨M,Ω,meas,μ,hμ,step,start,h⟩ := alg
  obtain ⟨cost,_,hi,_,he,hp,_⟩ := h _ (F.valid_reference hm)
  have all := fun ω : Fin m → S => h _ (F.valid_secret hm ω)
  choose costs vals hh using all
  rw [he]
  apply Adaptive.randomized_transfer step start (F.reference m) F.secret (feasible F.H)
    cost vals (by positivity) F.hdiag F.hU.le (F.disagreement hm) _ _ _
      (fun ω q => (F.secret_bounds hm ω q).2) hi (fun ω => (hh ω).2.1)
  · intro ω
    obtain ⟨hf,hv⟩ := F.chosen_spec ω hm
    rw [← hv]
    exact (hh ω).2.2.2.2 _ hf
  · apply hp.mono
    rintro t ⟨qs,out,hs,hf,hc,_⟩
    exact ⟨qs,out,hs,hf,hc⟩
  · intro ω
    apply (hh ω).2.2.2.1.mono
    rintro t ⟨qs,out,hs,_,_,hv⟩
    exact ⟨qs,out,hs,hv⟩
  · intro q hf
    exact F.maximum _ (fun j => ⟨(visible_bounds (q j) hm).1,hf j⟩)

def blockSize (I S : Type) [Fintype I] [Fintype S] : ℝ :=
  (Fintype.card I : ℝ) * Fintype.card S

omit [DecidableEq S] in
theorem size_pos : 0 < blockSize I S := by
  unfold blockSize
  exact mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_pos.mpr Fintype.card_pos)

theorem exponential (hc : F.score < c)
    (B : ∀ m, (Query I S m → ℝ) → ℝ)
    (alg : ∀ m, 0 < m → Achieves F.H m c (B m)) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ m : ℕ in atTop,
      Real.exp (γ * (blockSize I S * m)) ≤ B m (F.reference m) := by
  apply Exponent.eventually_exp_bound (fun m => B m (F.reference m))
    size_pos (Nat.cast_pos.mpr (Fintype.card_pos (α := I))) F.hU F.hζ
    ((div_lt_iff₀ F.hW).mp hc)
  exact (eventually_gt_atTop 0).mono fun m hm => F.transfer hm (alg m hm)

end Flat
end Tight.Hardness
