import Compose
import Radius
import Polynomial
import Densities

/-! From an actual strict polynomial to a flat certificate, and a fixed
    family of public instances that works for all machines at each size. -/
noncomputable section
namespace Tight
open Set Filter
namespace Certificate

theorem realize (hs : Smoothing.ScalarStep) : Smoothing.Analytical scores := by
  rintro _ ⟨I,fi,ni,de,F,M,hM,rfl⟩
  obtain ⟨S,fs,ad,ds,H,hH,hC,hq⟩ := common_group F
  obtain ⟨d,a,K,U,ha,hK,hU,hb,hd,hcurv⟩ := Polynomial.estimates F H hq
  obtain ⟨L,hL,hr⟩ := Smoothing.R_bounds H
  have hcard : (0:ℝ) < Fintype.card S := Nat.cast_pos.mpr Fintype.card_pos
  have room : 0 < a * (1/(Fintype.card S:ℝ))^2 := by positivity
  obtain ⟨u⟩ := Smoothing.cut_exists hs H hK room (Smoothing.dR I)
    Smoothing.R_nonneg (Smoothing.R_far I) (Smoothing.R_near I) hL (fun x => (hr x).2)
  let A : Smoothing.Data I S := {
    H := H
    hH := hH
    hC := hC
    J := F.J
    θ := u.θ
    d := d
    dθ := u.derivs
    U := U
    diag := M
    ζ := u.ζ
    a := a
    K := K
    A := u.A
    B := u.B
    hζ := u.hζ
    ha := ha.le
    hK := hK
    hW := F.pos (1,0) ⟨⟨zero_le_one,le_rfl⟩,⟨le_rfl,zero_le_one⟩⟩
    bounds := hU
    maximum := fun w hw => hM.2 ⟨w,fun j => ⟨(hw j).1,(hw j).2.trans_eq (hq j)⟩,rfl⟩
    balance := hb
    bounded := hd
    curv := hcurv
    range := u.range
    near := u.near
    far := u.far
    firstCutoff := u.first
    secondCutoff := u.second
    room := u.room }
  exact ⟨I,S,fi,ni,fs,ad,ds,A,rfl⟩

end Certificate

namespace Hardness
variable {I S : Type} [Fintype I] [Nonempty I] [Fintype S] [AddGroup S] [DecidableEq S]

/-- The threshold size and exponent are uniform in the randomized
    state machine. The public oracle is fixed before quantifying over it. -/
theorem Flat.uniform (F : Flat I S) {c : ℝ} (hc : F.score < c) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ m : ℕ in atTop,
      valid (F.reference m) ∧
      ∀ B : (Query I S m → ℝ) → ℝ, Achieves F.H m c B →
        Real.exp (γ * (Flat.blockSize I S * m)) ≤ B (F.reference m) := by
  have hD : 0 < Flat.blockSize I S := Flat.size_pos
  have hk : 0 < (Fintype.card I:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hgap := (div_lt_iff₀ F.hW).mp hc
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
  refine ⟨F.valid_reference hm',?_⟩
  intro B halg
  rw [← mul_assoc, div_mul_cancel₀ _ hD.ne']
  exact Exponent.exp_bound_at (Nat.cast_nonneg m) hk F.hU hgap hm (F.transfer hm' halg)

end Hardness
end Tight
