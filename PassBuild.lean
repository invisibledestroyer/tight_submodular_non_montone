import PassScheme

/-! A lower-certificate description contains only η and integer grid sizes.
The LP, its dual, every cutoff, and every list are reconstructed. -/
namespace Tight.FiniteLP
open Tight.Certificate

abbrev Sizes := ℕ × ℕ

def Mesh.sizes (g : Mesh) : Sizes := (g.L,g.m)

def Densities.validate (P : Densities) (s : Sizes) : Option Mesh :=
  if h : 2 ≤ s.1 ∧ 2 ≤ s.2 ∧ ∀ i, (P.p i).den ∣ s.2 then
    some ⟨P.d,P.p,s.1,s.2,P.hd,P.hp,h.1,h.2.1,h.2.2⟩
  else none

lemma Densities.validated {P : Densities} {s : Sizes} {g : Mesh}
    (h : P.validate s = some g) : g.dens = P ∧ g.sizes = s := by
  unfold validate at h
  split at h
  · cases h
    exact ⟨rfl,rfl⟩
  contradiction

lemma Mesh.validate_sizes (g : Mesh) : g.dens.validate g.sizes = some g := by
  have h : 2 ≤ g.sizes.1 ∧ 2 ≤ g.sizes.2 ∧ ∀ i, (g.dens.p i).den ∣ g.sizes.2 :=
    ⟨g.hL,g.hm,g.integral⟩
  rw [Densities.validate,dif_pos h]
  rfl

variable {η : ℚ}

def buildPasses (he : 0 < η) : Cutoff → List Sizes → Option (List Mesh)
  | _, [] => some []
  | c, s :: ss => ((c.cover he).validate s).bind fun g =>
      (buildPasses he (g.nextCut he c) ss).map (g :: ·)

lemma build_sound (he : 0 < η) (hu : η < 1/4) {c : Cutoff} {ss : List Sizes} {gs : List Mesh}
    (h : buildPasses he c ss = some gs) :
    gs.map Mesh.sizes = ss ∧ Grid.Good scheme η 0 c gs := by
  induction ss generalizing c gs with
  | nil =>
    simp only [buildPasses,Option.some.injEq] at h
    subst gs
    exact ⟨rfl,trivial⟩
  | cons s ss ih =>
    rw [buildPasses,Option.bind_eq_some_iff] at h
    obtain ⟨g,hg,h⟩ := h
    rw [Option.map_eq_some_iff] at h
    obtain ⟨rest,hr,rfl⟩ := h
    obtain ⟨hp,hs⟩ := Densities.validated hg
    obtain ⟨hen,hgood⟩ := ih hr
    refine ⟨by rw [List.map_cons,hs,hen],⟨he,hu,hp⟩,?_,?_⟩
    · change (0:ℝ) ≤ g.alpha
      exact_mod_cast g.alpha_bounds.1
    change Grid.Good scheme η 0 (advance η c g) rest
    rwa [advance,dif_pos he]

lemma build_complete (he : 0 < η) {c : Cutoff} {t : ℝ} {gs : List Mesh}
    (h : Grid.Good scheme η t c gs) :
    buildPasses he c (gs.map Mesh.sizes) = some gs := by
  induction gs generalizing c with
  | nil => rfl
  | cons g gs ih =>
    obtain ⟨_,_,hp⟩ := h.1
    have hv : (c.cover he).validate g.sizes = some g := by
      rw [← hp,g.validate_sizes]
    have ht := h.2.2
    change Grid.Good scheme η t (advance η c g) gs at ht
    rw [advance,dif_pos he] at ht
    rw [List.map_cons,buildPasses,hv]
    change (buildPasses he (g.nextCut he c) (gs.map Mesh.sizes)).map (g :: ·) = _
    rw [ih ht]
    rfl

abbrev Description := ℚ × List Sizes

def decodeLower (a : Description) : Option (List Mesh) :=
  if h : 0 < a.1 ∧ a.1 < 1/4 ∧ a.2.length = Grid.rounds a.1 then
    buildPasses h.1 initial a.2
  else none

def LowerValid (η : ℚ) (gs : List Mesh) : Prop :=
  0 < η ∧ η < 1/4 ∧ gs.length = Grid.rounds η ∧
  Grid.Good scheme η (floor gs:ℝ) initial gs

theorem decode_sound {a : Description} {gs : List Mesh} (h : decodeLower a = some gs) :
    LowerValid a.1 gs := by
  unfold decodeLower at h
  split at h
  · rename_i ha
    obtain ⟨hl,hg⟩ := build_sound ha.1 ha.2.1 h
    have hh := congrArg List.length hl
    rw [List.length_map] at hh
    exact ⟨ha.1,ha.2.1,hh.trans ha.2.2,good_floor hg⟩
  contradiction

theorem decode_complete {gs : List Mesh} (h : LowerValid η gs) :
    decodeLower (η,gs.map Mesh.sizes) = some gs := by
  unfold decodeLower
  split
  · exact build_complete h.1 h.2.2.2
  · rename_i hn
    exact False.elim (hn ⟨h.1,h.2.1,by simpa using h.2.2.1⟩)

theorem near_description {ε : ℝ} (he : 0 < ε) :
    ∃ a : Description, ∃ gs, decodeLower a = some gs ∧ C - ε < lowerValue a.1 gs := by
  obtain ⟨η,hη,hu⟩ := exists_rat_btwn (show 0 < min (ε/9) (1/4:ℝ) by positivity)
  have hl : 0 < η := by exact_mod_cast hη
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hu
  have hq := (quarter_iff η).mp h₂
  obtain ⟨gs,hlen,hg,hv⟩ := near_lower hl hq
  refine ⟨(η,gs.map Mesh.sizes),gs,decode_complete ⟨hl,hq,hlen,hg⟩,?_⟩
  exact (show C - ε < C - 9*(η:ℝ) by linarith only [h₁]).trans_le hv

end Tight.FiniteLP
#print axioms Tight.FiniteLP.decode_sound
#print axioms Tight.FiniteLP.near_description
