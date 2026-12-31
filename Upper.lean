import Uniform
import Step

/-!
# The query obstruction for Definition 1

No smoothing or hardness hypothesis. The main theorem uses the nonnegative
extended-real integral, so infinite expected cost is explicitly covered.
All reference and hidden paths terminate almost surely, with no uniform
bound on depth. Only the reference cost is required to be measurable.
-/
noncomputable section
namespace Tight
open Set MeasureTheory Filter MatroidReview.Transcript Certificate Hardness
open scoped ENNReal

theorem flatten_all : Hardness.Flatten Certificate.scores :=
  Smoothing.flatten (Certificate.realize (fun _ he => Step.exists_scalar he))

theorem C_lower : Real.exp (-1) ≤ C := flat_bracket.1.trans (flat_le flatten_all)

theorem C_pos : 0 < C := Certificate.pos flatten_all

theorem excludes {c : ℝ} (hc : C < c) : Obstructs c ∧ c ∉ poly :=
  query_bound flatten_all hc

namespace Hardness
variable {I S : Type} [Fintype I] [Nonempty I] [Fintype S] [AddGroup S] [DecidableEq S]
  {m : ℕ}

/-- The same public machine and tape distribution are used on every oracle.
    The guarantee is against every feasible comparison set. -/
def HardAt (H : I → Finset S) (f : Query I S m → ℝ) (c lower : ℝ) : Prop :=
  ∀ (M Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (step : Ω → M → Option (Sum (Query I S m) (Query I S m × (ℝ → M))))
    (start : Ω → M) (cost : (Query I S m → ℝ) → Ω → ℕ)
    (val : (Query I S m → ℝ) → Ω → ℝ),
    AEStronglyMeasurable (fun ω => (cost f ω : ℝ)) μ →
    (∀ g, valid g → Integrable (val g) μ ∧
      (∀ᵐ ω ∂μ, ∃ qs out, Path (step ω) g (start ω) qs out ∧
        feasible H out.1 ∧ qs.length = cost g ω + 1 ∧ val g ω = out.2) ∧
      ∀ q, feasible H q → c * g q ≤ ∫ ω, val g ω ∂μ) →
    ENNReal.ofReal lower ≤ ∫⁻ ω, ENNReal.ofReal (cost f ω : ℝ) ∂μ

theorem Flat.hard_at (F : Flat I S) {c : ℝ} (hc : F.score < c) (hm : 0 < m)
    (hlarge : 2 * (2 * Fintype.card I * F.U) / (c * F.J 1 0 - F.diag) ≤
        Real.exp (F.ζ ^ 2 / 4 * (m : ℝ))) :
    HardAt F.H (F.reference m) c (Real.exp (F.ζ ^ 2 / 4 * (m : ℝ))) := by
  intro M Ω meas μ hμ step start cost val hcost hall
  let z := fun ω => (cost (F.reference m) ω : ℝ)
  have hz : 0 ≤ᵐ[μ] z := Filter.Eventually.of_forall (fun ω => Nat.cast_nonneg _)
  by_cases hi : Integrable z μ
  · rw [← ofReal_integral_eq_lintegral_ofReal hi hz]
    apply ENNReal.ofReal_le_ofReal
    apply Exponent.exp_bound_at (Nat.cast_nonneg m)
      (Nat.cast_pos.mpr (Fintype.card_pos (α := I))) F.hU ((div_lt_iff₀ F.hW).mp hc) hlarge
    have href := hall _ (F.valid_reference hm)
    have hs := fun ω : Fin m → S => hall _ (F.valid_secret hm ω)
    apply Adaptive.randomized_transfer step start (F.reference m) F.secret
      (feasible F.H) z (fun ω => val (F.secret ω))
      (by positivity) F.hdiag F.hU.le (F.disagreement hm) _ _ _
      (fun ω q => (F.secret_bounds hm ω q).2) hi (fun ω => (hs ω).1)
    · intro ω
      obtain ⟨hf,hv⟩ := F.chosen_spec ω hm
      rw [← hv]
      exact (hs ω).2.2 _ hf
    · apply href.2.1.mono
      rintro t ⟨qs,out,hp,hf,he,_⟩
      exact ⟨qs,out,hp,hf,by rw [he]; simp [z]⟩
    · intro ω
      apply (hs ω).2.1.mono
      rintro t ⟨qs,out,hp,_,_,hv⟩
      exact ⟨qs,out,hp,hv⟩
    · intro q hf
      exact F.maximum _ (fun j => ⟨(Blocks.visible_bounds (q j) hm).1,hf j⟩)
  · have hv : ¬ HasFiniteIntegral z μ := fun h => hi ⟨hcost,h⟩
    rw [hasFiniteIntegral_iff_ofReal hz, ENNReal.not_lt_top] at hv
    rw [hv]
    exact le_top

theorem Flat.hard_family (F : Flat I S) {c : ℝ} (hc : F.score < c) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ m : ℕ in atTop,
      valid (F.reference m) ∧
      HardAt F.H (F.reference m) c (Real.exp (γ * (Flat.blockSize I S * m))) := by
  have hD : 0 < Flat.blockSize I S := Flat.size_pos
  have hrate : 0 < F.ζ ^ 2 / 4 := div_pos (sq_pos_of_pos F.hζ) (by norm_num)
  refine ⟨F.ζ ^ 2 / 4 / Flat.blockSize I S, div_pos hrate hD, ?_⟩
  have harg : Tendsto (fun m : ℕ => F.ζ ^ 2 / 4 * (m : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hrate
  have hlarge : ∀ᶠ m : ℕ in atTop,
      2 * (2 * Fintype.card I * F.U) / (c * F.J 1 0 - F.diag) ≤
        Real.exp (F.ζ ^ 2 / 4 * (m : ℝ)) :=
    (Real.tendsto_exp_atTop.comp harg).eventually (eventually_ge_atTop _)
  apply (hlarge.and (eventually_gt_atTop 0)).mono
  rintro m ⟨hm,hm'⟩
  rw [← mul_assoc, div_mul_cancel₀ _ hD.ne']
  exact ⟨F.valid_reference hm', F.hard_at hc hm' hm⟩

end Hardness

/-- Theorem 2(ii). The public family, exponent and minimum size depend on c,
    never on the machine. The number of elements is |I|·|S|·m. -/
theorem upper {c : ℝ} (hc : C < c) :
    ∃ (I S : Type) (_ : Fintype I) (_ : Nonempty I) (_ : Fintype S)
      (_ : AddGroup S) (_ : DecidableEq S) (H : I → Finset S)
      (f : ∀ m, Query I S m → ℝ) (γ : ℝ), 0 < γ ∧
      ∀ᶠ m : ℕ in atTop, valid (f m) ∧
        HardAt H (f m) c (Real.exp (γ * (Flat.blockSize I S * m))) := by
  obtain ⟨r,hr,hrc⟩ := Grid.below glb hc
  obtain ⟨_,⟨I,S,fi,ni,fs,ad,de,F,rfl⟩,hlt⟩ := flatten_all r hr c hrc
  exact ⟨I,S,fi,ni,fs,ad,de,F.H,F.reference,F.hard_family hlt⟩

end Tight
