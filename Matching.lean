import Certificate
import Algorithm

/-!
# Matching the two bounds

The algorithm classes are specified by sets of performance profiles: each
algorithm contributes all its (optimum, output) pairs, or (optimum, expected
output) in a randomized class. Supplying such a class and compiling legal
schemes into members are separate from verifying their approximation ratios.
-/
noncomputable section
namespace Tight.Match
open Set Certificate Hardness
variable {State G : Type*} {d : Grid.Scheme State G}

abbrev Profile := Set (ℝ × ℝ)
abbrev Family := Set Profile
abbrev Trial := ℕ → ℝ → ℝ → ℝ → ℝ → Prop

def ratios (A : Family) : Set ℝ :=
  {r | ∃ a ∈ A, ∀ V out : ℝ, (V,out) ∈ a → r*V ≤ out}

/-- The compilation obligation says precisely which local data must be
produced on every input. It contains no lower bound on the output ratio.
The zero-optimum branch needs only nonnegativity. -/
def Implements (d : Grid.Scheme State G) (T : Trial) (A : Family) : Prop :=
  ∀ (η : ℚ) (gs : List G) (t : ℝ), 0 < (η:ℝ) → (η:ℝ) < 1/4 →
    gs.length = Grid.rounds η → 0 ≤ t → t ≤ 1 → Grid.Good d η t d.initial gs →
    ∃ a ∈ A, ∀ V out : ℝ, (V,out) ∈ a →
      (V = 0 ∧ 0 ≤ out) ∨ (0 < V ∧ T gs.length η t V out)

def Sound (T : Trial) : Prop :=
  ∀ {p : ℕ} {η t V out : ℝ}, 0 ≤ η → 0 ≤ V →
    T p η t V out → (t - 8*η) * V ≤ out

theorem det_sound : Sound Algorithm.Det := by
  intro p η t V out he hv h
  linarith only [Algorithm.deterministic h, mul_nonneg he hv]

theorem rand_sound : Sound Algorithm.Rand := by
  intro p η t V out he hv h
  linarith only [Algorithm.randomized hv h, mul_nonneg he hv]

/-- Lower bound: choose finitely many passes at adaptive cutoffs and prove
    the guarantee from their row evaluations, on the actual outer iterations. -/
theorem attain {A : Family} {T : Trial} (hC : 0 < C) (lift : Grid.Lift d scores)
    (impl : Implements d T A) (hs : Sound T) {ε : ℝ} (he : 0 < ε) :
    C - ε ∈ ratios A := by
  obtain ⟨η,gs,hη,hl,_,hn,hg,ht,hε⟩ := Grid.prepare hC le_one glb lift he
  obtain ⟨a,ha,h⟩ := impl η gs (C-η) hη hl hn ht (by linarith [le_one]) hg
  refine ⟨a,ha,?_⟩
  intro V out hx
  rcases h V out hx with ⟨rfl,hv⟩ | ⟨hv,run⟩
  · simpa using hv
  · exact (mul_le_mul_of_nonneg_right hε hv.le).trans (hs hη.le hv.le run)

theorem lower {D R : Family}
    (smooth : Flatten scores) (lift : Grid.Lift d scores)
    (det : Implements d Algorithm.Det D) (rand : Implements d Algorithm.Rand R)
    {ε : ℝ} (he : 0 < ε) :
    C - ε ∈ ratios D ∧ C - ε ∈ ratios R :=
  ⟨attain (pos smooth) lift det det_sound he,attain (pos smooth) lift rand rand_sound he⟩

/-- Supremum, with no assumption of attainment at the endpoint. -/
theorem limit {A : Set ℝ} (ha : ∀ ε : ℝ, 0 < ε → C - ε ∈ A)
    (hu : A ⊆ poly) (smooth : Flatten scores) : IsLUB A C := by
  constructor
  · intro c hc
    exact le_of_not_gt (fun h => (query_bound smooth h).2 (hu hc))
  · intro b hb
    by_contra! h
    have h1 := hb (ha ((C-b)/2) (by linarith))
    linarith

theorem matched {D R : Family} (smooth : Flatten scores) (lift : Grid.Lift d scores)
    (det : Implements d Algorithm.Det D) (rand : Implements d Algorithm.Rand R)
    (dpoly : ratios D ⊆ poly) (rpoly : ratios R ⊆ poly) :
    IsLUB (ratios D) C ∧ IsLUB (ratios R) C ∧ IsLUB poly C := by
  have h₁ : ∀ ε : ℝ, 0 < ε → C - ε ∈ ratios D :=
    fun _ he => (lower smooth lift det rand he).1
  have h₂ : ∀ ε : ℝ, 0 < ε → C - ε ∈ ratios R :=
    fun _ he => (lower smooth lift det rand he).2
  exact ⟨limit h₁ dpoly smooth,limit h₂ rpoly smooth,
    limit (fun ε he => dpoly (h₁ ε he)) (Subset.refl _) smooth⟩

/-- These same inputs also force equality with the flat threshold.
    No polynomial approximation of arbitrary flat functions is assumed. -/
theorem same_floors {D : Family} (smooth : Flatten scores) (lift : Grid.Lift d scores)
    (det : Implements d Algorithm.Det D) (dpoly : ratios D ⊆ poly) :
    flatThreshold = C := by
  refine le_antisymm (flat_le smooth) ?_
  by_contra! h
  let ε := (C - flatThreshold)/2
  have ha := attain (pos smooth) lift det det_sound (show 0 < ε by unfold ε; linarith)
  exact (flat_upper flat_inhabited (show flatThreshold < C - ε by unfold ε; linarith)).2
    (dpoly ha)

end Tight.Match
