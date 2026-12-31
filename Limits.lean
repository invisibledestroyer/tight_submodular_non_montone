import Hardness
import Grid

/-! Query threshold. The definition of the query model allows nonuniform
machines for each shape of the public partition. -/
noncomputable section
namespace Tight.Hardness
open Filter Set

def flatScores : Set ℝ :=
  {r | ∃ (I S : Type) (_ : Fintype I) (_ : Nonempty I) (_ : Fintype S)
         (_ : AddGroup S) (_ : DecidableEq S) (F : Flat I S), F.score = r}

def Obstructs (c : ℝ) : Prop :=
  ∃ (I S : Type) (_ : Fintype I) (_ : Nonempty I) (_ : Fintype S)
      (_ : AddGroup S) (_ : DecidableEq S) (H : I → Finset S)
      (f : ∀ m, Query I S m → ℝ),
    (∀ m, 0 < m → valid (f m)) ∧
    ∀ B : ∀ m, (Query I S m → ℝ) → ℝ,
    (∀ m, 0 < m → Achieves H m c (B m)) →
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ m : ℕ in atTop,
        Real.exp (γ * (Flat.blockSize I S * m)) ≤ B m (f m)

/-- A relaxation of standard polynomial-query algorithms. The polynomial
is uniform, while the choice of state machine can vary with the public data. -/
def poly : Set ℝ :=
  {c | ∃ P : Polynomial ℝ,
    ∀ (I S : Type) [Fintype I] [Nonempty I] [Fintype S] [AddGroup S]
      [DecidableEq S] (H : I → Finset S),
    ∃ B : ∀ m, (Query I S m → ℝ) → ℝ,
      (∀ m, 0 < m → Achieves H m c (B m)) ∧
      ∀ m, 0 < m → ∀ f, valid f → B m f ≤ P.eval (Flat.blockSize I S * m)}

theorem Obstructs.not_poly {c : ℝ} (h : Obstructs c) : c ∉ poly := by
  rintro ⟨P,hp⟩
  obtain ⟨I,S,fi,ni,fs,ad,de,H,f,hf,hard⟩ := h
  obtain ⟨B,alg,hB⟩ := hp I S H
  obtain ⟨γ,hγ,hg⟩ := hard B alg
  apply Exponent.no_polynomial_eval_bound (fun m => B m (f m)) Flat.size_pos hγ hg P
  exact (eventually_gt_atTop 0).mono fun m hm => hB m hm (f m) (hf m hm)

theorem obstruction {c r : ℝ} (hr : r ∈ flatScores) (hc : r < c) : Obstructs c := by
  obtain ⟨I,S,fi,ni,fs,ad,de,F,rfl⟩ := hr
  exact ⟨I,S,fi,ni,fs,ad,de,F.H,F.reference,fun _ hm => F.valid_reference hm,
    F.exponential hc⟩

/-- Reducing polynomial scores to flat scores is the analytic input.
    It suffices to preserve a strict upper target. -/
def Flatten (scores : Set ℝ) : Prop :=
  ∀ r ∈ scores, ∀ c : ℝ, r < c → ∃ t ∈ flatScores, t < c

theorem upper {C c : ℝ} {scores : Set ℝ} (hinf : IsGLB scores C)
    (smooth : Flatten scores) (hc : C < c) : Obstructs c ∧ c ∉ poly := by
  obtain ⟨r,hr,hl⟩ := Grid.below hinf hc
  obtain ⟨t,ht,htc⟩ := smooth r hr c hl
  have h := obstruction ht htc
  exact ⟨h,h.not_poly⟩

def flatThreshold : ℝ := sInf flatScores

theorem flat_nonnegative : (0:ℝ) ∈ lowerBounds flatScores := by
  rintro _ ⟨I,S,fi,ni,fs,ad,de,F,rfl⟩
  exact div_nonneg F.hdiag F.hW.le

theorem flat_upper {c : ℝ} (hne : flatScores.Nonempty) (hc : flatThreshold < c) :
    Obstructs c ∧ c ∉ poly :=
  upper (isGLB_csInf hne ⟨0,flat_nonnegative⟩)
    (fun r hr _ h => ⟨r,hr,h⟩) hc

end Tight.Hardness
