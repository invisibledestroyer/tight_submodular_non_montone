import StageUniform
import LocalMoveRun
import MatroidRun

/-! Equations (6.7) and (6.12) for the executable residual search. -/
namespace Tight.FiniteLP.Stage
open Finset Tight.Greedy Tight.LocalMoves Tight.Exec Tight.MatroidRun
variable {n : ℕ} {A : Type} [Fintype A] (s : Stage) (u : Point (Fin n))
    (d : DenseList s u A)

def firstColor (n : ℕ) : s.Color n := ⟨0,s.searchColors_pos n⟩

variable {M : Mat n} {test : Greedy.Sub n → Bool} {le : ℝ → ℝ → Bool}
    {f : Finset (Fin n) → ℝ} {B V : ℝ}

noncomputable def terminal (test : Greedy.Sub n → Bool) (f : Greedy.Sub n → ℝ)
    (le : ℝ → ℝ → Bool) (B : ℝ) :=
  s.search u test ((s.table u d).law.Φ f) le B (s.firstColor n)

def SparseGood (M : Mat n) (f : Greedy.Sub n → ℝ) (V : ℝ)
    (a : State (Fin n) (s.Color n)) : Prop :=
  s.res u M.ind a.W ∧
    (∑ i, s.dsDet u d f a i * u.real i) ≤
    (∑ X, s.g.weights.sparse X * s.sbDet u d f a X) + (s.η:ℝ)*V/4

theorem terminal_good (ht : ∀ Y, test Y = true ↔ M.ind Y) (hx : Hull M u.real)
    (hc : ∀ a b, le a b = true ↔ a ≤ b) (hn : 0 < n)
    (hf : Compare.Submodular f) (hnn : ∀ U, 0 ≤ f U) (hu : ∀ U, f U ≤ n*B)
    (hb : 0 < B) (hBV : B ≤ V) (ho : ∀ U, M.ind U → f U ≤ V) :
    s.SparseGood u d M f V (s.terminal u d test f le B) := by
  letI : Nonempty (s.Color n) := ⟨s.firstColor n⟩
  have hμ : ∀ o, 0 ≤ (s.table u d).μ o := fun o => by
    have h := s.table_nn u d o
    change 0 ≤ ((s.table u d).μ o:ℝ) at h
    exact_mod_cast h
  have hR : ∑ o, (s.table u d).μ o ≤ s.g.Rpass s.η := by
    have h := s.table_total u d
    change (∑ o, ((s.table u d).μ o:ℝ)) ≤ (s.g.Rpass s.η:ℝ) at h
    exact_mod_cast h
  have hh := s.potential_bounds (s.table u d) (E := ⟨test,f⟩)
    hb (fun U => ⟨hnn U,hu U⟩) hμ hR
  have hs := s.search_spec u ht hx hc hn hb (s.firstColor n)
    (hh _).1 (fun a _ => (hh a).2)
  refine ⟨hs.legal,?_⟩
  rw [s.price_pairing,← s.total_slope]
  exact s.search_bound u (s.table u d).law ht hx hc hn hf hnn hu hb hBV
    (s.firstColor n) (s.table_disjoint u d) (s.table_nn u d) (s.table_total u d)
    (fun o => ⟨(s.color_range o.1).1,(s.color_limits o.1).2⟩) (s.table_tail u d hn)
    (fun a hw => s.table_bound u a d (Packing.ofMat M) ht hw hf hnn ho)

variable [Encodable A]

def selectSparse {R : Type} [Field R] (le : R → R → Bool) (B : R) :=
  s.querySearch u (s.table u d) le B (s.firstColor n)

theorem selectSparse_pure {R : Type} [Field R] (le : R → R → Bool) (B : R) :
    (s.selectSparse u d le B).Pure :=
  s.querySearch_pure _ _ _ _ _

theorem selectSparse_spec {E : Env (Fin n) ℝ} {O : Greedy.Sub n}
    (ht : ∀ Y, E.test Y = true ↔ M.ind Y) (hx : Hull M u.real)
    (hc : ∀ a b, le a b = true ↔ a ≤ b) (hn : 0 < n)
    (hf : Compare.Submodular E.value) (hnn : ∀ U, 0 ≤ E.value U)
    (hb : 0 < baseValue E.value) (loops : ∀ i, M.ind {i})
    (ho : ∀ U, M.ind U → E.value U ≤ E.value O) (w : Rate) :
    (s.selectSparse u d le (baseValue E.value)).Safe E w
      (s.searchCost w n (Fintype.card (s.Color n)) (Fintype.card (s.Outcomes n A)))
      (s.SparseGood u d M E.value (E.value O)) := by
  apply (s.querySearch_exact u (s.table u d) E le (baseValue E.value)
    (s.firstColor n) w).mono (le_refl _)
  rintro _ rfl
  exact s.terminal_good u d ht hx hc hn hf hnn (full_domain E.value hn hf (hnn ∅))
    hb (base_le M E.value loops ho) ho

end Tight.FiniteLP.Stage
#print axioms Tight.FiniteLP.Stage.terminal_good
#print axioms Tight.FiniteLP.Stage.selectSparse_pure
#print axioms Tight.FiniteLP.Stage.selectSparse_spec
