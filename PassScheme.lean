import PassConstants
import GridLiminf

namespace Tight.FiniteLP
open Tight.Certificate

def initial : Cutoff := ⟨1/2,by norm_num,by norm_num⟩

def legal (η : ℚ) (c : Cutoff) (g : Mesh) : Prop :=
  ∃ he : 0 < η, η < 1/4 ∧ g.dens = c.cover he

lemma quarter_iff (η : ℚ) : (η:ℝ) < 1/4 ↔ η < 1/4 := by
  have h : (((1:ℚ)/4:ℚ):ℝ) = (1:ℝ)/4 := by norm_num
  rw [← h, Rat.cast_lt]

def advance (η : ℚ) (c : Cutoff) (g : Mesh) : Cutoff :=
  if he : 0 < η then g.nextCut he c else c

noncomputable def scheme : Grid.Scheme Cutoff Mesh where
  initial := initial
  legal := legal
  next := advance
  lp _ _ g := (g.alpha:ℝ)

lemma advance_drop {η : ℚ} {c : Cutoff} {g : Mesh} (h : legal η c g) :
    (advance η c g : ℚ) < (c:ℚ) := by
  obtain ⟨he,_⟩ := h
  rw [advance,dif_pos he]
  exact g.next_lt he c

/-- Uses the density list of the current state, before computing the next cutoff. -/
theorem fine : Lift.Fine scheme := by
  intro η he hu c δ hδ _
  have hp : 0 < η := by exact_mod_cast he
  have ht : η < 1/4 := (quarter_iff η).mp hu
  obtain ⟨g,hg,A,hA⟩ := (c.cover hp).exists_estimates hδ
  exact ⟨g,⟨hp,ht,hg⟩,g.d,A,hA⟩

theorem lift_grid : Grid.Lift scheme scores := Lift.grid_of_fine fine

theorem good_grids {η : ℚ} (he : 0 < η) (hu : η < 1/4) :
    ∃ gs : List Mesh, gs.length = Grid.rounds η ∧
      Grid.Good scheme η (C - (η:ℝ)) initial gs :=
  Grid.build_list C_pos.le Certificate.le_one glb lift_grid
    (by exact_mod_cast he) ((quarter_iff η).mpr hu) initial (Grid.rounds η)

def floor : List Mesh → ℚ
  | [] => 1
  | g :: gs => min g.alpha (floor gs)

def lowerValue (η : ℚ) (gs : List Mesh) := max 0 (floor gs - 8*η)

lemma floor_mem (gs : List Mesh) : 0 ≤ floor gs ∧ floor gs ≤ 1 := by
  induction gs with
  | nil => simp [floor]
  | cons g gs ih =>
    rw [floor]
    exact ⟨le_min g.alpha_bounds.1 ih.1,(min_le_left _ _).trans g.alpha_bounds.2⟩

lemma floor_lower {η : ℚ} {c : Cutoff} {gs : List Mesh} {t : ℝ}
    (ht : t ≤ 1) (h : Grid.Good scheme η t c gs) : t ≤ (floor gs:ℝ) := by
  induction gs generalizing c with
  | nil => simpa [floor]
  | cons g gs ih =>
    rw [floor,Rat.cast_min]
    exact le_min h.2.1 (ih h.2.2)

lemma good_floor {η : ℚ} {c : Cutoff} {gs : List Mesh} {t : ℝ}
    (h : Grid.Good scheme η t c gs) : Grid.Good scheme η (floor gs:ℝ) c gs := by
  suffices ∀ u : ℝ, u ≤ (floor gs:ℝ) → Grid.Good scheme η u c gs from this _ le_rfl
  induction gs generalizing c with
  | nil => exact fun _ _ => trivial
  | cons g gs ih =>
    intro u hu
    rw [floor,Rat.cast_min,le_min_iff] at hu
    exact ⟨h.1,hu.1,ih h.2.2 _ hu.2⟩

theorem near_lower {η : ℚ} (he : 0 < η) (hu : η < 1/4) :
    ∃ gs : List Mesh, gs.length = Grid.rounds η ∧
      Grid.Good scheme η (floor gs:ℝ) initial gs ∧ C - 9*(η:ℝ) ≤ lowerValue η gs := by
  obtain ⟨gs,hlen,h⟩ := good_grids he hu
  have he' : (0:ℝ) < η := by exact_mod_cast he
  have hf := floor_lower (by linarith only [Certificate.le_one,he']) h
  refine ⟨gs,hlen,good_floor h,?_⟩
  exact (show C - 9*(η:ℝ) ≤ (floor gs:ℝ) - 8*η by linarith only [hf]).trans
    (by exact_mod_cast (le_max_right (0:ℚ) (floor gs - 8*η)))

end Tight.FiniteLP
#print axioms Tight.FiniteLP.fine
#print axioms Tight.FiniteLP.lift_grid
#print axioms Tight.FiniteLP.near_lower
