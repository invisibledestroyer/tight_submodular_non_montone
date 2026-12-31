import PassClass

namespace Tight.FiniteLP.Stage
variable (s : Stage)

def ξ : ℚ := s.M / ((s.M:ℚ)+s.g.L)
def a : ℚ := s.η*s.g.pMin/2
def q : ℚ := 1-s.η

lemma Mq : (0:ℚ) < s.M := by exact_mod_cast s.M_pos

lemma M_big : 2*(s.g.L:ℚ) ≤ s.M := by exact_mod_cast s.spec.2.2.1

lemma M_integral (j : Fin s.g.d) : (s.g.p j).den ∣ s.M := s.spec.2.1 j

lemma M_slack : s.g.Kpass / ((s.M:ℚ)-s.g.L) ≤ s.g.kpass s.η := s.spec.2.2.2.2.1
lemma M_ratio : (s.g.L:ℚ)/s.M ≤ s.g.nu s.η := s.spec.2.2.2.2.2

lemma budget_step : s.g.B * s.g.kpass s.η = s.η/10 := by
  have h := s.g.B_pos
  unfold Mesh.kpass
  field_simp

lemma K_small : s.g.Kpass / (s.M:ℚ) ≤ s.g.kpass s.η :=
  (div_le_div_of_nonneg_left s.g.Kpass_pos.le (by linarith only [s.M_big,s.g.L_pos])
    (sub_le_self _ s.g.L_pos.le)).trans s.M_slack

lemma nu_le : s.g.nu s.η ≤ s.η := by
  have h : 1 ≤ s.g.Rpass s.η := le_add_of_nonneg_right (div_nonneg s.g.B_pos.le s.pos.le)
  have hb : 1 ≤ 100*s.g.Rpass s.η*(s.g.Kpass+1) := by
    exact one_le_mul_of_one_le_of_one_le (by linarith only [h]) (by linarith only [s.g.Kpass_pos])
  exact div_le_self s.pos.le hb

lemma ξ_pos : 0 < s.ξ := div_pos s.Mq (add_pos s.Mq s.g.L_pos)

lemma ξ_le : s.ξ ≤ 1 := (div_le_one (add_pos s.Mq s.g.L_pos)).mpr
  (le_add_of_nonneg_right s.g.L_pos.le)

lemma ξ_scale : s.ξ * (1 + s.g.L/(s.M:ℚ)) = 1 := by
  have h := s.Mq
  have hl := s.g.L_pos
  unfold ξ
  field_simp

lemma ξ_lower : 1-s.η ≤ s.ξ := by
  have h := s.M_ratio.trans s.nu_le
  have hh := mul_le_of_le_one_left (div_nonneg s.g.L_pos.le s.Mq.le) s.ξ_le
  linarith only [s.ξ_scale,h,hh]

lemma ξ_safe {v b : ℚ} (hv : 0 ≤ v) (hs : s.sparse v) (hb : 0 ≤ b)
    (hl : b ≤ s.g.L) :
    0 ≤ s.ξ*b*v ∧ s.ξ*b*v + s.ξ ≤ 1 := by
  have h : v ≤ 1/(s.M:ℚ) := hs
  have hh : b*v ≤ (s.g.L:ℚ)/s.M := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul hl h hv s.g.L_pos.le
  exact ⟨mul_nonneg (mul_nonneg s.ξ_pos.le hb) hv,by
    linarith only [s.ξ_scale,mul_le_mul_of_nonneg_left hh s.ξ_pos.le]⟩

lemma q_range : 0 < s.q ∧ s.q < 1 := by
  unfold q
  constructor <;> linarith only [s.pos,s.small]

lemma a_range : 0 < s.a ∧ s.a < s.η := by
  have hp := s.g.pMin_pos
  have hu := (s.g.pMin_le ⟨0,s.g.hd⟩).trans (s.g.hp _).2.le
  have he := s.pos
  unfold a
  exact ⟨by positivity,by linarith only [he,mul_le_of_le_one_right he.le hu]⟩

end Tight.FiniteLP.Stage
#print axioms Tight.FiniteLP.Stage.ξ_safe
#print axioms Tight.FiniteLP.Stage.ξ_lower
#print axioms Tight.FiniteLP.Stage.K_small
