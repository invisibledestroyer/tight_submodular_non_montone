import Outer
import Pass
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Algorithm side
The inner algorithm supplies pass data for each iterate. The random case
needs only unconditional identities implied by the conditional moment estimates,
so no independence between consecutive iterates is required.
-/
noncomputable section
namespace Tight.Algorithm
open Finset MeasureTheory Outer

variable {p n s : ℕ} {P : Region n} {o : Vec n} {K η α V out : ℝ}

lemma average {a b e : ℝ} {price : ℕ → ℝ} (hs : 0 < s)
    (hc : ∀ t < s^2, a ≤ b + price t)
    (hb : ∑ t ∈ range (s^2), price t ≤ (s:ℝ)^2 * e) : a ≤ b + e := by
  have h : ∑ _ ∈ range (s^2), a ≤ ∑ t ∈ range (s^2), (b + price t) :=
    sum_le_sum (fun i hi => hc i (mem_range.mp hi))
  rw [sum_add_distrib] at h
  simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_pow] at h
  apply le_of_mul_le_mul_left _ (show 0 < (s:ℝ)^2 by positivity)
  linarith only [h,hb]

/-- Deterministic row data include the computed direction, coordinate by
    coordinate, before taking its pairing with the comparator. -/
def DetRows (p : ℕ) (η α V v K : ℝ) (x o u : Vec n) : Prop :=
  ∃ A : Fin p → Compare.Pass (Fin n), Compare.Scheme A η α V v ∧
    (∀ j, Compare.DeterministicRows (A j) η V) ∧
    (∀ j, (A j).rows.x = x) ∧ (∀ j, (A j).rows.o = o) ∧
    ∀ i, (∑ j, Compare.direction (A j).rows (A j).dual (1 - η) i) =
      (Fintype.card (Fin p) : ℝ) * (K * u i)

theorem DetRows.bound {v : ℝ} {x u : Vec n} (h : DetRows p η α V v K x o u) :
    (α - 6*η)*V ≤ v + K * gap u o x := by
  obtain ⟨A,hA,hr,hx,ho,hd⟩ := h
  have hp := Compare.mean_pairing A (fun _ => 1-η) x o (fun i => K * u i) hx ho hd
  have eq : (∑ i, K * u i * (o i - x i)) = K * gap u o x := by
    simp only [gap, mul_sum,mul_assoc]
  rw [eq] at hp
  exact (Compare.Deterministic.of_rows A hA hr hp).bound

def RandRows (p : ℕ) (η α V v d : ℝ) (x o : Vec n) : Prop :=
  ∃ (A : Fin p → Compare.Pass (Fin n)) (ξ : Fin p → ℝ) (y : Vec n),
    Compare.Scheme A η α V v ∧
    (∀ j, Compare.RandomizedRows (A j) η V (ξ j)) ∧
    (∀ j, (A j).rows.x = x) ∧ (∀ j, (A j).rows.o = o) ∧
    (∀ i, (∑ j, Compare.direction (A j).rows (A j).dual (ξ j) i) =
      (Fintype.card (Fin p) : ℝ) * y i) ∧ d = gap y o x

theorem RandRows.bound {v d : ℝ} {x : Vec n} (h : RandRows p η α V v d x o) :
    (α - 3*η)*V ≤ v + d := by
  obtain ⟨A,ξ,y,hA,hr,hx,ho,hd,rfl⟩ := h
  exact (Compare.Randomized.of_rows A ξ hA hr (Compare.mean_pairing A ξ x o y hx ho hd)).bound

/-- One deterministic run, including the inner pass data.
    The scalar out denotes the value of the best feasible output. -/
def Det (p : ℕ) (η α V out : ℝ) : Prop :=
  ∃ (n s : ℕ) (P : Region n) (o : Vec n) (K : ℝ) (x u : ℕ → Vec n)
    (v : ℕ → ℝ), 0 < s ∧ P.mem o ∧ 0 ≤ K ∧ 3*K*n ≤ 2*s*η*V ∧
    Run P s x u ∧ ∀ t < s^2, v t ≤ out ∧
      DetRows p η α V (v t) K (x t) o (u t)

theorem deterministic (h : Det p η α V out) :
    (α - 7*η)*V ≤ out := by
  obtain ⟨n,s,P,o,K,x,u,v,hs,ho,hK,hscale,run,hpass⟩ := h
  have hb := run.budget hs ho hK hscale
  have h := average (a := (α - 6*η)*V) (b := out) hs (fun t ht =>
    (hpass t ht).2.bound.trans (add_le_add_left (hpass t ht).1 _)) hb
  linarith only [h]

section Probability
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Average the pathwise estimate, then use one mean comparison per time. -/
theorem ideal {a : ℝ} (hs : 0 < s) (ho : P.mem o) (hK : 0 ≤ K)
    (hscale : 3*K*n ≤ 2*s*η*V)
    (x u : Ω → ℕ → Vec n) (run : ∀ᵐ ω ∂μ, Run P s (x ω) (u ω))
    (hint : ∀ t < s^2, Integrable (fun ω => K * gap (u ω t) o (x ω t)) μ)
    (hc : ∀ t < s^2, a ≤ out + ∫ ω, K * gap (u ω t) o (x ω t) ∂μ) :
    a ≤ out + η*V := by
  refine average hs hc ?_
  let z := fun (t : ℕ) (ω : Ω) => K * gap (u ω t) o (x ω t)
  have hi : ∀ t ∈ range (s^2), Integrable (z t) μ := fun t ht => hint t (mem_range.mp ht)
  have hu : ∀ᵐ ω ∂μ, ∑ t ∈ range (s^2), z t ω ≤ (s:ℝ)^2 * (η*V) :=
    run.mono (fun _ he => he.budget hs ho hK hscale)
  rw [← integral_finset_sum _ hi]
  have h := integral_mono_ae (integrable_finset_sum _ hi) (integrable_const _) hu
  simpa using h

omit [IsProbabilityMeasure μ] in
/-- Coupled capped draws. The loss variable b can be the indicator of the
    first cap failure. Its probability bound is an input. -/
theorem capped {v w b : Ω → ℝ} (hV : 0 ≤ V)
    (hv : Integrable v μ) (hw : Integrable w μ) (hb : Integrable b μ)
    (hfail : (∫ ω, b ω ∂μ) ≤ η)
    (h : ∀ᵐ ω ∂μ, v ω ≤ w ω + b ω * V) :
    (∫ ω, v ω ∂μ) ≤ (∫ ω, w ω ∂μ) + η * V := by
  have hx := integral_mono_ae hv (hw.add (hb.mul_const V)) h
  simp only [Pi.add_apply] at hx
  rw [integral_add hw (hb.mul_const V), integral_mul_const] at hx
  exact hx.trans (add_le_add_right (mul_le_mul_of_nonneg_right hfail hV) _)

/-- v is the candidate value before rounding, d the exact pairing at the
    observed iterate, best and actual the ideal and capped final rewards. -/
def RandomData (μ : Measure Ω) (p : ℕ) (η α V out : ℝ) : Prop :=
  ∃ (n s : ℕ) (P : Region n) (o : Vec n) (K : ℝ) (x u : Ω → ℕ → Vec n)
    (v d : ℕ → Ω → ℝ) (best actual b : Ω → ℝ),
    0 < s ∧ P.mem o ∧ 0 ≤ K ∧ 3*K*n ≤ 2*s*η*V ∧
    (∀ᵐ ω ∂μ, Run P s (x ω) (u ω)) ∧
    Integrable best μ ∧ Integrable actual μ ∧ Integrable b μ ∧
    (∫ ω, b ω ∂μ) ≤ η ∧ (∀ᵐ ω ∂μ, best ω ≤ actual ω + b ω * V) ∧
    out = (∫ ω, actual ω ∂μ) ∧
    ∀ t < s^2, Integrable (v t) μ ∧ Integrable (d t) μ ∧
      Integrable (fun ω => K * gap (u ω t) o (x ω t)) μ ∧
      (∀ᵐ ω ∂μ, RandRows p η α V (v t ω) (d t ω) (x ω t) o) ∧
      (∫ ω, v t ω ∂μ) ≤ (∫ ω, best ω ∂μ) ∧
      (∫ ω, d t ω ∂μ) = (∫ ω, K * gap (u ω t) o (x ω t) ∂μ)

theorem random_bound (hV : 0 ≤ V) (h : RandomData μ p η α V out) :
    (α - 5*η)*V ≤ out := by
  obtain ⟨n,s,P,o,K,x,u,v,d,best,actual,b,hs,ho,hK,hscale,run,
    hb,ha,hb',hfail,hloss,rfl,data⟩ := h
  have hcap := capped hV hb ha hb' hfail hloss
  have hi : (α - 3*η)*V ≤ (∫ ω, best ω ∂μ) + η*V := by
    apply ideal hs ho hK hscale x u run (fun t ht => (data t ht).2.2.1)
    intro t ht
    obtain ⟨hv,hd,_,hp,hr,he⟩ := data t ht
    have hx := integral_mono_ae (integrable_const ((α - 3*η)*V)) (hv.add hd)
      (hp.mono (fun _ h => h.bound))
    simp only [Pi.add_apply] at hx
    rw [integral_add hv hd, he] at hx
    simp only [integral_const,probReal_univ,one_smul] at hx
    exact hx.trans (add_le_add_left hr _)
  linarith only [hi,hcap]

end Probability

def Rand (p : ℕ) (η α V out : ℝ) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω),
    IsProbabilityMeasure μ ∧ RandomData μ p η α V out

theorem randomized (hV : 0 ≤ V) (h : Rand p η α V out) :
    (α - 5*η)*V ≤ out := by
  obtain ⟨Ω,m,μ,hμ,hdata⟩ := h
  exact random_bound hV hdata

end Tight.Algorithm
