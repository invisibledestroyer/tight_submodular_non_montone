import ProductStage

/-! Rational choices in (6.2). -/
namespace Tight.FiniteLP.Stage
open Finset
variable (s : Stage)

def γ : ℚ := min (s.a/2) (min ((1/(s.g.m:ℚ))/2)
  (s.a * (1/(s.g.m:ℚ)) * s.g.kpass s.η / (16*s.g.Kpass)))
def ζ : ℚ := s.g.kpass s.η * s.γ / (16*s.g.Kpass)
def denseRate (z : ℚ) := s.a + s.q*z

lemma γ_pos : 0 < s.γ := by
  have ha := s.a_range.1
  have hm := s.g.m_q
  have hk := s.g.kpass_pos s.pos
  have hK := s.g.Kpass_pos
  unfold γ
  positivity

lemma ζ_pos : 0 < s.ζ :=
  div_pos (mul_pos (s.g.kpass_pos s.pos) s.γ_pos) (mul_pos (by norm_num) s.g.Kpass_pos)

lemma γ_a : s.γ ≤ s.a/2 := min_le_left _ _

lemma rational_h : s.g.h = ((1/(s.g.m:ℚ) : ℚ) : ℝ) := by simp [Mesh.h]

lemma γ_h : (s.γ:ℝ) ≤ s.g.h := by
  have hh : s.γ ≤ (1/(s.g.m:ℚ))/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hm := div_pos (one_pos : (0:ℚ)<1) s.g.m_q
  rw [s.rational_h,Rat.cast_le]
  linarith only [hh,hm]

lemma γ_err :
    (s.γ:ℝ) ≤ s.a * s.g.h * s.g.kpass s.η / (16*(s.g.Kpass:ℝ)) := by
  rw [s.rational_h,← Rat.cast_mul,← Rat.cast_mul,show (16:ℝ) = ((16:ℚ):ℝ) from by norm_num,
    ← Rat.cast_mul,← Rat.cast_div, Rat.cast_le]
  exact (min_le_right _ _).trans (min_le_right _ _)

lemma denseRate_range {z : ℚ} (hz : 0 ≤ z) (hu : z ≤ 1) :
    s.a ≤ s.denseRate z ∧ s.denseRate z ≤ 1-s.a := by
  have hp := (s.g.pMin_le ⟨0,s.g.hd⟩).trans (s.g.hp _).2.le
  have hq := mul_le_of_le_one_right s.q_range.1.le hu
  unfold denseRate a q at *
  constructor
  · exact le_add_of_nonneg_right (mul_nonneg (by linarith only [s.small]) hz)
  linarith only [hq,mul_le_of_le_one_right s.pos.le hp]

lemma denseRate_level {z : ℚ} (hz : 0 ≤ z) (hu : z ≤ 1) :
    s.a/2 ≤ s.denseRate z ∧ s.denseRate z + s.q*s.γ ≤ 1-s.a/2 := by
  obtain ⟨hl,hr⟩ := s.denseRate_range hz hu
  constructor <;> linarith only [hl,hr,s.a_range.1,s.γ_a,
    mul_le_of_le_one_left s.γ_pos.le s.q_range.2.le]

lemma denseRate_feasible {z : ℚ} (j : Fin s.g.d) (hz : z ≤ s.g.p j) :
    s.denseRate z ≤ s.g.p j := by
  have h := mul_le_mul_of_nonneg_left hz s.q_range.1.le
  unfold denseRate a q at *
  linarith only [h,mul_le_mul_of_nonneg_left (s.g.pMin_le j) s.pos.le,
    mul_nonneg s.pos.le s.g.pMin_pos.le]

lemma arm_error :
    (s.g.Kpass:ℝ) * (2*s.ζ/s.γ + 2*s.γ/(s.a*s.g.h) + 2*s.ζ/s.g.h)
      ≤ s.g.kpass s.η := by
  have hk : (0:ℝ) < s.g.kpass s.η := by exact_mod_cast s.g.kpass_pos s.pos
  have hK : (0:ℝ) < s.g.Kpass := by exact_mod_cast s.g.Kpass_pos
  have hγ : (0:ℝ) < s.γ := by exact_mod_cast s.γ_pos
  have ha : (0:ℝ) < s.a := by exact_mod_cast s.a_range.1
  have hh := s.g.h_pos
  have hζ : (0:ℝ) < s.ζ := by exact_mod_cast s.ζ_pos
  have e₁ : (s.g.Kpass:ℝ) * (2*s.ζ/s.γ) = (s.g.kpass s.η:ℝ)/8 := by
    rw [ζ,Rat.cast_div,Rat.cast_mul,Rat.cast_mul,Rat.cast_ofNat]
    field_simp
    ring
  have e₂ : (s.g.Kpass:ℝ) * (2*s.γ/(s.a*s.g.h)) ≤ (s.g.kpass s.η:ℝ)/8 := by
    refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left s.γ_err (by norm_num : (0:ℝ) ≤ 2))
      (mul_nonneg ha.le hh.le)) hK.le).trans_eq ?_
    field_simp
    ring
  have e₃ := mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left (by positivity : (0:ℝ) ≤ 2*s.ζ) hγ s.γ_h) hK.le
  linarith only [hk,e₁,e₂,e₃]

variable {I : Type} [Fintype I] (u : Point I)
def armSet (j : Fin s.g.d) : Finset I :=
  univ.filter (fun i => s.dense (u.x i) ∧ s.idx (u.x i) = j)

lemma arm_mem (j : Fin s.g.d) (i : I) :
    i ∈ s.armSet u j ↔ s.dense (u.x i) ∧ s.idx (u.x i) = j := by simp [armSet]

lemma arm_pos (j : Fin s.g.d) {i : I} (hi : i ∈ s.armSet u j) : 0 < u.real i := by
  unfold Point.real
  exact_mod_cast (show (0:ℚ) < u.x i from s.c.property.1.trans_le ((s.arm_mem u j i).mp hi).1)

end Tight.FiniteLP.Stage
#print axioms Tight.FiniteLP.Stage.denseRate_level
#print axioms Tight.FiniteLP.Stage.arm_error
