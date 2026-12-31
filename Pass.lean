import Compare

/-! Pass interfaces for the outer iteration. The finite sets indexing rows
may have different sizes in different passes. The constructors below need
row-level data and do not assume the desired comparison inequality. -/
namespace Tight.Compare
open Finset

variable {ι I : Type*} [Fintype ι] [Fintype I]
  {η αStar V value price : ℝ}

/-- Evaluations of all passes at one outer iterate, deterministic version. -/
def Deterministic (ι : Type*) [Fintype ι] (η αStar V value price : ℝ) : Prop :=
  ∃ α cmp reward pairing : ι → ℝ,
    0 ≤ η ∧ 4 * η ≤ 1 ∧ 0 ≤ αStar ∧ αStar ≤ 1 ∧ 0 ≤ V ∧
    (∀ j, αStar ≤ α j) ∧ (∀ j, 0 ≤ cmp j) ∧
    0 < (Fintype.card ι : ℝ) ∧ 1 ≤ η * Fintype.card ι ∧
    (∑ j, (V - cmp j)) ≤ V ∧
    (∑ j, reward j) ≤ (Fintype.card ι : ℝ) * value ∧
    (∑ j, pairing j) = (Fintype.card ι : ℝ) * price ∧
    (∀ j, α j * (1 - 4 * η) * cmp j ≤ reward j + pairing j + η * V)

/-- Evaluations of all passes using conditional means for ideal random draws. -/
def Randomized (ι : Type*) [Fintype ι] (η αStar V value price : ℝ) : Prop :=
  ∃ α cmp reward pairing : ι → ℝ,
    0 ≤ η ∧ 4 * η ≤ 1 ∧ 0 ≤ αStar ∧ αStar ≤ 1 ∧ 0 ≤ V ∧
    (∀ j, αStar ≤ α j) ∧ (∀ j, 0 ≤ cmp j) ∧
    0 < (Fintype.card ι : ℝ) ∧ 1 ≤ η * Fintype.card ι ∧
    (∑ j, (V - cmp j)) ≤ V ∧
    (∑ j, reward j) ≤ (Fintype.card ι : ℝ) * value ∧
    (∑ j, pairing j) = (Fintype.card ι : ℝ) * price ∧
    (∀ j, α j * (1 - η) * cmp j ≤ reward j + pairing j + η * V / 10)

theorem Deterministic.bound (h : Deterministic ι η αStar V value price) :
    (αStar - 6 * η) * V ≤ value + price := by
  obtain ⟨_, _, _, _, hη, h4, hα, hα1, hv, ha, hc, hN, hηN, hl, hr, hp, hd⟩ := h
  exact deterministic_average hη h4 hα hα1 hv ha hc hN hηN hl hr hp hd

theorem Randomized.bound (h : Randomized ι η αStar V value price) :
    (αStar - 3 * η) * V ≤ value + price := by
  obtain ⟨_, _, _, _, hη, h4, hα, hα1, hv, ha, hc, hN, hηN, hl, hr, hp, hd⟩ := h
  exact randomized_average hη h4 hα hα1 hv ha hc hN hηN hl hr hp hd

/-- Finite row enumerations and numerical data associated with a single pass. -/
structure Pass (I : Type*) where
  numSparse : ℕ
  numDense : ℕ
  numOrdinary : ℕ
  rows : Grid I (Fin numSparse) (Fin numDense) (Fin numOrdinary)
  dual : Dual (Fin numSparse) (Fin numDense) (Fin numOrdinary)
  α : ℝ
  κ : ℝ
  cmp : ℝ
  reward : ℝ

/-- Shared inputs from the homogeneous dual identity, grid slopes and the
top prefix. The normal row inequalities and sparse hypotheses differ below. -/
structure CommonRows (p : Pass I) (η V : ℝ) : Prop where
  dual_identity : identityAt p.rows p.dual p.α
  κ_nonneg : 0 ≤ p.κ
  cost : budget p.dual * p.κ ≤ η / 10
  candidate : p.rows.t ≤ p.reward
  slopes : ArmSlopes p.rows
  top : (∑ i, p.rows.π i * p.rows.o i) ≤ p.rows.top
  threshold : -(p.κ * V) ≤ ∑ i, p.rows.π i * p.rows.x i

/-- Inputs for one pass of Algorithm 2. The last field is (6.7). -/
structure DeterministicRows (p : Pass I) (η V : ℝ) : Prop extends CommonRows p η V where
  witness : (1 - 4 * η) * p.cmp ≤ p.rows.witness
  slack : ∀ n, -(p.κ * V) ≤ p.rows.ordinary n
  singleton : ∀ X, p.rows.diff X ≤ (1 - η) * ∑ i, p.rows.m X i * p.rows.o i
  search : ∑ i, sparsePrice p.rows p.dual (1 - η) i * p.rows.x i ≤
    (∑ X, p.dual.sparse X * p.rows.sb X) + η * V / 4

/-- Inputs for one pass of Algorithm 4. ξ is M/(M+L) on this pass. -/
structure RandomizedRows (p : Pass I) (η V ξ : ℝ) : Prop extends CommonRows p η V where
  witness : (1 - η) * p.cmp ≤ p.rows.witness
  slack : ∀ n, 0 ≤ p.rows.ordinary n
  tangent : ∀ X, p.rows.diff X ≤ ξ * ∑ i, p.rows.m X i * p.rows.o i
  derivative : ∀ X, p.rows.sb X = ξ * ∑ i, p.rows.m X i * p.rows.x i

/-- A common list of passes, including the omitted-band loss and the
domination of their mean reward by the output candidate. -/
structure Scheme (P : ι → Pass I) (η αStar V value : ℝ) : Prop where
  eta_nonneg : 0 ≤ η
  eta_small : 4 * η ≤ 1
  alpha_nonneg : 0 ≤ αStar
  alpha_le : αStar ≤ 1
  nonneg : 0 ≤ V
  minimum : ∀ j, αStar ≤ (P j).α
  cmp_nonneg : ∀ j, 0 ≤ (P j).cmp
  num_pos : 0 < (Fintype.card ι : ℝ)
  many : 1 ≤ η * Fintype.card ι
  omitted : (∑ j, (V - (P j).cmp)) ≤ V
  reward : (∑ j, (P j).reward) ≤ (Fintype.card ι : ℝ) * value

/-- Construction from the actual deterministic row bounds and signed directions. -/
theorem Deterministic.of_rows (P : ι → Pass I)
    (s : Scheme P η αStar V value)
    (rows : ∀ j, DeterministicRows (P j) η V)
    (hp : (∑ j, pairing (P j).rows (P j).dual (1 - η)) =
      (Fintype.card ι : ℝ) * price) :
    Deterministic ι η αStar V value price := by
  refine ⟨fun j => (P j).α, fun j => (P j).cmp, fun j => (P j).reward,
    fun j => pairing (P j).rows (P j).dual (1 - η), s.eta_nonneg, s.eta_small,
    s.alpha_nonneg, s.alpha_le, s.nonneg, s.minimum, s.cmp_nonneg, s.num_pos,
    s.many, s.omitted, s.reward, hp, ?_⟩
  intro j
  have r := rows j
  exact deterministic_pass (P j).rows (P j).dual r.dual_identity
    (s.alpha_nonneg.trans (s.minimum j)) s.eta_nonneg r.κ_nonneg s.nonneg
    r.cost r.witness r.candidate r.slack r.slopes r.singleton r.search r.top r.threshold

/-- Construction from the actual randomized row bounds and signed directions. -/
theorem Randomized.of_rows (P : ι → Pass I) (ξ : ι → ℝ)
    (s : Scheme P η αStar V value)
    (rows : ∀ j, RandomizedRows (P j) η V (ξ j))
    (hp : (∑ j, pairing (P j).rows (P j).dual (ξ j)) =
      (Fintype.card ι : ℝ) * price) :
    Randomized ι η αStar V value price := by
  refine ⟨fun j => (P j).α, fun j => (P j).cmp, fun j => (P j).reward,
    fun j => pairing (P j).rows (P j).dual (ξ j), s.eta_nonneg, s.eta_small,
    s.alpha_nonneg, s.alpha_le, s.nonneg, s.minimum, s.cmp_nonneg, s.num_pos,
    s.many, s.omitted, s.reward, hp, ?_⟩
  intro j
  have r := rows j
  exact randomized_pass (P j).rows (P j).dual r.dual_identity
    (s.alpha_nonneg.trans (s.minimum j)) r.κ_nonneg s.nonneg
    r.cost r.witness r.candidate r.slack r.slopes r.tangent r.derivative r.top r.threshold

/-- Pairing commutes with averaging the computed directions for a common
outer iterate x and fixed comparison indicator o. -/
theorem mean_pairing (P : ι → Pass I) (q : ι → ℝ) (x o d : I → ℝ)
    (hx : ∀ j, (P j).rows.x = x) (ho : ∀ j, (P j).rows.o = o)
    (hd : ∀ i, (∑ j, direction (P j).rows (P j).dual (q j) i) =
      (Fintype.card ι : ℝ) * d i) :
    (∑ j, pairing (P j).rows (P j).dual (q j)) =
      (Fintype.card ι : ℝ) * (∑ i, d i * (o i - x i)) := by
  unfold pairing
  simp_rw [hx, ho]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_mul, hd, mul_assoc]

end Tight.Compare

#print axioms Tight.Compare.Deterministic.of_rows
#print axioms Tight.Compare.Randomized.of_rows
#print axioms Tight.Compare.mean_pairing
