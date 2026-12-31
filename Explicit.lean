import Limits
import Half
import Mathlib.Algebra.Group.Fin.Basic

/-! A fully explicit family for c > 1/2: no analytic lifting hypothesis. -/
noncomputable section
namespace Tight.Hardness
open Blocks Half

lemma half_density : density ({0} : Finset (Fin 2)) = 1/2 := by
  norm_num [density]

def halfFlat {ζ : ℝ} (hz : 0 < ζ) (ho : ζ < 1) : Flat Unit (Fin 2) where
  H := fun _ => {0}
  hH := fun _ => Finset.singleton_nonempty _
  hC := fun _ => ⟨1, by decide⟩
  J := fun u v => J ζ (u ()) (v ())
  ref := fun w => J0 (w ())
  dr := by
    intro x y h _ hxy hh _
    exact J_DR hz (hxy.1 ()) (hxy.2 ()) (hh.1 ()) (hh.2 ())
  dr0 := by
    intro x y h _ hxy hh _
    exact J0_DR (hxy ()) (hh ())
  U := 1
  diag := 1/2
  ζ := ζ
  hU := one_pos
  hdiag := by norm_num
  hζ := hz
  hW := by
    change (0:ℝ) < J ζ 1 0
    rw [J_corner ho]
    positivity
  bounds := fun _ _ hu hv => J_bounds hz (hu ()).1 (hu ()).2 (hv ()).1 (hv ()).2
  nonneg := fun _ hw => (J0_bounds (hw ()).1 (hw ()).2).1
  maximum := fun _ hw => (J0_bounds (hw ()).1 ((hw ()).2.trans (density_bounds _).2)).2
  agree := by
    intro u v _ _ h
    rw [J_agree (h ()), half_density]
    congr 1
    ring

theorem half_obstruction {c : ℝ} (hc : 1/2 < c) :
    Obstructs c ∧ c ∉ poly := by
  obtain ⟨ζ,hz,ho,hj⟩ := exists_band hc
  have h := obstruction (r := (halfFlat hz ho).score) (c := c)
    ⟨Unit,Fin 2,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
      halfFlat hz ho,rfl⟩ ((div_lt_iff₀ (halfFlat hz ho).hW).mpr hj)
  exact ⟨h,h.not_poly⟩

theorem flat_inhabited : flatScores.Nonempty := by
  let f := halfFlat (ζ := 1/2) (by norm_num) (by norm_num)
  exact ⟨f.score,Unit,Fin 2,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,f,rfl⟩

theorem flat_glb : IsGLB flatScores flatThreshold :=
  isGLB_csInf flat_inhabited ⟨0,flat_nonnegative⟩

theorem flat_le_half : flatThreshold ≤ 1/2 := by
  by_contra! he
  obtain ⟨ζ,hz,ho,hj⟩ := exists_band he
  have ht : flatThreshold ≤ (halfFlat hz ho).score := flat_glb.1
    ⟨Unit,Fin 2,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
      halfFlat hz ho,rfl⟩
  exact ht.not_gt ((div_lt_iff₀ (halfFlat hz ho).hW).mpr hj)

end Tight.Hardness
