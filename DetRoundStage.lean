import DetRoundPack

/-! Full deterministic oracle wrapper for rounding in a feasible stage,
including construction of the packing by independence tests. -/
namespace Tight.FiniteLP.Stage
open Tight.DetRound Tight.Exec Tight.Packing Tight.Compare Tight.Sampling Finset
variable {I Ω R : Type} [DecidableEq I] [Fintype I] [Encodable I]
    [Fintype Ω] [Encodable Ω] (s : Stage) (u : Point I)
    (W : Finset I) (p : Ω → ℚ) (Z : Ω → Finset I) (l : List I)

def packedProg : Prog I R (Mixture I) :=
  (packProg Prod.fst (s.edges I) (s.packedLabels u W)).bind fun z =>
    .done (layerMix Prod.fst z.2 (1/s.M) (List.finRange s.M))

def packingCost (n : ℕ) (w : Rate) : ℕ := packCost (n * (s.M+1)) s.M w

theorem packed_pure : (s.packedProg u W (R := R)).Pure :=
  (pack_pure Prod.fst (s.edges I) (s.packedLabels u W)).bind fun _ => True.intro

theorem packed_exact (E : Env I R) (w : Rate) :
    (s.packedProg u W).Safe E w (s.packingCost (Fintype.card I) w)
      (· = s.packedMixture u E.test W) := by
  have h := pack_safe Prod.fst (s.edges I) (s.packedLabels u W) E w
  simp only [Label,Fintype.card_prod,Fintype.card_option,Fintype.card_fin] at h
  exact h.bind (c := 0) (by rintro _ rfl; rfl)

def detRoundProg [Field R] (rel : R → R → Bool) : Prog I R (Finset I) :=
  (s.packedProg u W).bind fun L => roundProg rel p Z l L

theorem detRound_pure [Field R] (rel : R → R → Bool) :
    (s.detRoundProg u W p Z l rel).Pure :=
  (s.packed_pure u W).bind fun L => round_pure rel p Z l L

def detRoundCost (n d k : ℕ) (w : Rate) : ℕ := s.packingCost n w + budget (s.M+n) n d k w

variable {W p Z l} {P : Finset I → Prop} (E : Env I ℝ) (w : Rate)
    {rel : ℝ → ℝ → Bool}

def detRoundCap (W : Finset I) (p : Ω → ℚ) (Z : Ω → Finset I) (l : List I)
    (test : Finset I → Bool) (cmp : Comparator I) (k : ℕ) :=
  Cap test cmp l k (refineMix (margQ p Z) l (s.packedMixture u test W))

theorem detRound_safe (M : Independent P) (ht : ∀ Y, E.test Y = true ↔ P Y)
    (hw : s.res u P W) (hle : ∀ x y, rel x y = true ↔ x ≤ y)
    (hl : Full l) (hf : Submodular E.value)
    (hn : ∀ o, 0 ≤ p o) (hu : ∑ o, p o = 1)
    (hc : Associated (fun o => (p o:ℝ)) Z)
    (hm : ∀ i, margQ p Z i ≤ s.packedRate u W i)
    {k : ℕ} (hk : s.detRoundCap u W p Z l E.test (DetRound.compare rel p Z l E.value) k) :
    (s.detRoundProg u W p Z l rel).Safe E w
      (s.detRoundCost (Fintype.card I) (Fintype.card Ω) k w)
      (fun U => P U ∧ (∑ o, (p o:ℝ)*E.value (Z o)) ≤ E.value U) := by
  obtain ⟨hv,hs,hlength,he⟩ := s.packed_spec u M ht hw
  have hlen : l.length = Fintype.card I := by
    have hu : l.toFinset = univ := by ext i; simp [hl.2 i]
    rw [← List.toFinset_card_of_nodup hl.1,hu,card_univ]
  have hdom (i) := (hm i).trans_eq (he i).symm
  have hy (i : I) : 0 ≤ margQ p Z i ∧ margQ p Z i ≤ coord (s.packedMixture u E.test W) i := by
    refine ⟨sum_nonneg ?_,hdom i⟩
    intro o _
    split
    · exact hn o
    exact le_rfl
  have hlength' := (refine_spec M l hv hy).2.2.1
  rw [hlength,hlen] at hlength'
  rw [detRoundProg,detRoundCost]
  apply (s.packed_exact u W E w).bind
  rintro _ rfl
  refine (DetRound.round_safe E w M ht hle hl hf hn hu hc hv hs hdom hk).mono ?_ (fun _ => id)
  rw [hlen]
  exact Nat.mul_le_mul_right _ (Nat.sub_le_sub_right hlength' 1)

theorem detRound_safe_all (M : Independent P) (ht : ∀ Y, E.test Y = true ↔ P Y)
    (hw : s.res u P W) (hle : ∀ x y, rel x y = true ↔ x ≤ y)
    (hl : Full l) (hf : Submodular E.value)
    (hn : ∀ o, 0 ≤ p o) (hu : ∑ o, p o = 1)
    (hc : Associated (fun o => (p o:ℝ)) Z)
    (hm : ∀ i, margQ p Z i ≤ s.packedRate u W i) :
    (s.detRoundProg u W p Z l rel).Safe E w
      (s.detRoundCost (Fintype.card I) (Fintype.card Ω) (Fintype.card I) w)
      (fun U => P U ∧ (∑ o, (p o:ℝ)*E.value (Z o)) ≤ E.value U) :=
  s.detRound_safe u E w M ht hw hle hl hf hn hu hc hm (cap_all _ _ _ _)

open Tight.Exec.Major

theorem major_packingCost : Major (fun n => s.packingCost n w) := by
  have h := size.mul (const (s.M+1))
  exact h.mul ((h.mul ((const s.M).mul (h.add (const 1)))).mul (const w.test))

theorem major_detRoundCost {D k : ℕ → ℕ} (hD : Major D) (c : ℕ)
    (hk : ∀ n, k n ≤ 2 + 2 * (Nat.log 2 (2*n) + c)) :
    Major (fun n => s.detRoundCost n (D n) (k n) w) :=
  (s.major_packingCost w).add (major_budget w ((const s.M).add size) hD c hk)

end Tight.FiniteLP.Stage
#print axioms Tight.FiniteLP.Stage.detRound_pure
#print axioms Tight.FiniteLP.Stage.detRound_safe_all
#print axioms Tight.FiniteLP.Stage.major_detRoundCost
