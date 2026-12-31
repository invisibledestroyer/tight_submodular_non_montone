import ExecPoly
import Upper

noncomputable section
namespace Tight.Final
open Tight.Exec Tight.FiniteLP Tight.Match Tight.Certificate

variable {η : ℚ} {gs : List Mesh} (h : LowerValid η gs)

/-- The comparison primitive receives exact oracle numbers. All other
parameters are computed from a single finite scheme, uniformly in n. -/
def randPolicy : Policy := random h realLE

def randFamily : Family :=
  {a | ∃ (η : ℚ) (gs : List Mesh) (h : LowerValid η gs), a = profile (randPolicy h)}

theorem rand_poly : ratios randFamily ⊆ Hardness.poly := by
  rintro c ⟨a,⟨η,gs,h,rfl⟩,hc⟩
  apply policy_poly hc (idealCost h valueRate)
    (fun n => idealCost h (coinRate.charge (depth h n)) n)
    (Polynomial.C (valFactor h:ℝ) * Polynomial.X ^ 5)
  · intro n
    exact fair h realLE
  · intro n M E hi
    exact random_safe h hi.tested realLE_iff hi.sub hi.nn coinRate
  · intro n M E hi
    have he := random_safe h hi.tested realLE_iff hi.sub hi.nn valueRate
    rwa [show valueRate.charge (depth h n) = valueRate by simp [valueRate,Rate.charge]] at he
  intro n hn
  simpa using value_bound h hn

include h in
theorem rand_at {c : ℝ} (hc : c ≤ (lowerValue η gs:ℝ)) : c ∈ ratios randFamily := by
  refine ⟨profile (randPolicy h),⟨η,gs,h,rfl⟩,?_⟩
  rintro V u ⟨n,M,E,O,hi,ho,hopt,he⟩
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
  exact (mul_le_mul_of_nonneg_right hc (hi.nn O)).trans
    (random_lower h hi.tested realLE_iff hi.sub hi.nn O ho hopt)

include h in
theorem lower_le : (lowerValue η gs:ℝ) ≤ C :=
  le_of_not_gt fun he => (Tight.excludes he).2 (rand_poly (rand_at h le_rfl))

theorem rand_attain (ε : ℝ) (he : 0 < ε) : C-ε ∈ ratios randFamily := by
  obtain ⟨a,gs,ha,hc⟩ := near_description he
  exact rand_at (decode_sound ha) hc.le

theorem rand_common : IsLUB (ratios randFamily) C ∧ IsLUB Hardness.poly C :=
  ⟨Match.limit (fun ε hε => rand_attain ε hε) rand_poly Tight.flatten_all,
    Match.limit (fun ε hε => rand_poly (rand_attain ε hε)) (Set.Subset.refl _) Tight.flatten_all⟩

end Tight.Final
#print axioms Tight.Final.rand_poly
#print axioms Tight.Final.lower_le
#print axioms Tight.Final.rand_common
