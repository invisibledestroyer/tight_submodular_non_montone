import DenseArmTest

/-! Local use of the common space in §5. Only the finitely many requested
    vectors must be allowed. No hypothesis is imposed at irrational biases. -/
noncomputable section
namespace Tight.FiniteLP.Stage
open Finset Tight.Sampling Tight.Compare Tight.LocalMoves Tight.DenseArm
variable {n : ℕ} {Ω : Type} [Fintype Ω] (s : Stage) (u : Point (Fin n))
  (a : State (Fin n) (s.Color n)) {f : Finset (Fin n) → ℝ} {r : ℚ}
  {V : ℝ} {P : Finset (Fin n) → Prop} {test : Finset (Fin n) → Bool}
  {μ : Ω → ℝ} {Y : (Fin n → ℝ) → Ω → Finset (Fin n)}
  {allowed : (Fin n → ℝ) → Prop} {v : Fin n → ℝ} {E : Finset (Fin n)}

/-- Nesting concerns a single coordinate i even if other biases are changed. -/
def ArmNested (allowed : (Fin n → ℝ) → Prop) (Y : (Fin n → ℝ) → Ω → Finset (Fin n)) :=
  ∀ x y, allowed x → allowed y → ∀ o i, x i ≤ y i → i ∈ Y x o → i ∈ Y y o

/-- The test guarantee at one bias vector. -/
def ArmApprox (μ : Ω → ℝ) (Y : (Fin n → ℝ) → Ω → Finset (Fin n)) (x : Fin n → ℝ) :=
  ∀ g : Finset (Fin n) → ℝ, Submodular g → (∀ U, 0 ≤ g U) →
    (1-(s.ζ:ℝ)) * draw (List.finRange n) x g ≤ (∑ o, μ o * g (Y x o)) ∧
    (∑ o, μ o * g (Y x o)) ≤ draw (List.finRange n) x g

def armEval (r : ℚ) (f : Finset (Fin n) → ℝ) (μ : Ω → ℝ)
    (Y : (Fin n → ℝ) → Ω → Finset (Fin n)) (x : Fin n → ℝ) :=
  ∑ o, μ o * s.armTest u a r f (Y x o)

def armChain (r : ℚ) (f : Finset (Fin n) → ℝ) (μ : Ω → ℝ)
    (Y : (Fin n → ℝ) → Ω → Finset (Fin n))
    (v : Fin n → ℝ) (E U : Finset (Fin n)) :=
  s.armEval u a r f μ Y (bump v (U ∩ E) ((s.q:ℝ)*s.γ))

lemma arm_zero :
    s.armChain u a r f μ Y v E ∅ = s.armEval u a r f μ Y v := by
  simp [armChain]

lemma armChain_submod (hf : Submodular f) (hr : 0 ≤ r ∧ r ≤ 1)
    (hw : ∀ o, 0 ≤ μ o) (hy : ArmNested allowed Y)
    (ha : ∀ U ⊆ E, allowed (bump v U ((s.q:ℝ)*s.γ))) :
    Submodular (s.armChain u a r f μ Y v E) := by
  let τ := (s.q:ℝ)*s.γ
  have hτ : 0 ≤ τ := mul_nonneg (by exact_mod_cast s.q_range.1.le) (by exact_mod_cast s.γ_pos.le)
  let val := fun U => bump v (U ∩ E) τ
  have hs (U : Finset (Fin n)) := ha (U ∩ E) inter_subset_right
  apply nested_law (s.armTest_submod u a hf hr) (fun o U => Y (val U) o) _ μ hw
  intro o i U
  have cmp (A B : Finset (Fin n)) (h : val A i ≤ val B i) :=
    hy _ _ (hs A) (hs B) o i h
  change i ∈ Y (val U) o ↔ i ∈ Y (val ∅) o ∨ i ∈ Y (val {i}) o ∧ i ∈ U
  by_cases hi : i ∈ U
  · have eq : val U i = val {i} i := by simp [val,bump,hi]
    have le : val ∅ i ≤ val U i := by
      simp [val,bump,hi]
      split <;> simp [hτ]
    exact ⟨fun h => .inr ⟨cmp _ _ eq.le h,hi⟩,
      fun h => h.elim (cmp _ _ le) (fun e => cmp _ _ eq.ge e.1)⟩
  have eq : val U i = val ∅ i := by simp [val,bump,hi]
  exact ⟨fun h => .inl (cmp _ _ eq.le h),
    fun h => h.elim (cmp _ _ eq.ge) (fun e => (hi e.2).elim)⟩

lemma arm_close {x : Fin n → ℝ} (M : Packing.Independent P) (ht : ∀ A, test A = true ↔ P A)
    (hw : s.res u P a.W) (hf : Submodular f) (hn : ∀ U, 0 ≤ f U)
    (ho : ∀ U, P U → f U ≤ V) (hr : 0 ≤ r ∧ r ≤ 1) (hu : r ≤ (s.g.L:ℚ)/s.M)
    (hx : ProbVec x) (h : s.ArmApprox μ Y x) :
    |s.armEval u a r f μ Y x - s.armMean u a r f x| ≤ s.ζ*((s.g.Kpass:ℝ)*V) := by
  obtain ⟨hl,hu'⟩ := h _ (s.armTest_submod u a hf hr) (s.armTest_nonneg u a hn hr)
  have hb := (s.armMean_bound u a M ht hw hf hn ho hr hu x hx).2
  have hζ : (0:ℝ) ≤ s.ζ := by exact_mod_cast s.ζ_pos.le
  have hK : (0:ℝ) ≤ s.g.Kpass := by exact_mod_cast s.g.Kpass_pos.le
  have hpos := mul_nonneg hζ (mul_nonneg hK ((hn _).trans (ho _ M.empty)))
  unfold armEval armMean
  unfold armMean at hb
  exact abs_le.mpr ⟨by linarith only [hl,mul_le_mul_of_nonneg_left hb hζ],
    by linarith only [hu',hpos]⟩

theorem armChain_ready {l : List (Fin n)} (M : Packing.Independent P)
    (ht : ∀ A, test A = true ↔ P A) (hw : s.res u P a.W)
    (hf : Submodular f) (hn : ∀ U, 0 ≤ f U) (ho : ∀ U, P U → f U ≤ V)
    (hr : 0 ≤ r ∧ r ≤ 1) (hu : r ≤ (s.g.L:ℚ)/s.M)
    (hμ : ∀ o, 0 ≤ μ o) (hy : ArmNested allowed Y)
    (ha : ∀ U ⊆ E, allowed (bump v U ((s.q:ℝ)*s.γ)))
    (happ : ∀ x, allowed x → s.ArmApprox μ Y x)
    (hv : ProbVec v) (hi : Interior v E s.a) (hl : l.Nodup) (he : l.toFinset = E) :
    s.armReady (s.armMean u a r f) v (s.armChain u a r f μ Y v E) l V := by
  subst E
  apply s.arm_ready (s.armMean_support u a hf hr)
    (s.armMean_bound u a M ht hw hf hn ho hr hu) hv hi
    (s.armChain_submod u a hf hr hμ hy ha) hl
  intro U hU
  rw [armChain,inter_eq_left.mpr hU]
  apply s.arm_close u a M ht hw hf hn ho hr hu _ (happ _ (ha U hU))
  have ha' : (0:ℝ) ≤ s.a := by exact_mod_cast s.a_range.1.le
  have hq : (0:ℝ) < s.q := by exact_mod_cast s.q_range.1
  have hγ : (0:ℝ) < s.γ := by exact_mod_cast s.γ_pos
  apply bump_prob hv (hi.mono hU) ((neg_nonpos.mpr ha').trans (mul_nonneg hq.le hγ.le))
  exact (mul_le_of_le_one_left hγ.le (by exact_mod_cast s.q_range.2.le)).trans
    (by exact_mod_cast (show s.γ ≤ s.a by linarith only [s.γ_a,s.a_range.1]))

end Tight.FiniteLP.Stage
#print axioms Tight.FiniteLP.Stage.armChain_submod
#print axioms Tight.FiniteLP.Stage.armChain_ready
