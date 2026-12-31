import ExecRandom
import Matching

noncomputable section
namespace Tight.Exec
open Tight.Match Tight.Greedy Finset
abbrev Policy := (n : ℕ) → Prog (Fin n) ℝ (Greedy.Sub n)

structure Instance {n : ℕ} (M : Mat n) (E : Env (Fin n) ℝ) : Prop where
  tested : ∀ U, E.test U = true ↔ M.ind U
  sub : Compare.Submodular E.value
  nn : ∀ U, 0 ≤ E.value U

def profile (t : Policy) : Profile :=
  {z | ∃ (n : ℕ) (M : Mat n) (E : Env (Fin n) ℝ) (O : Greedy.Sub n),
    Instance M E ∧ M.ind O ∧ (∀ U, M.ind U → E.value U ≤ E.value O) ∧
    z = (E.value O,(t n).mean E E.value)}

variable {n : ℕ} {M : Mat n} {E : Env (Fin n) ℝ} {t : Policy}

lemma maximizer (M : Mat n) (f : Greedy.Sub n → ℝ) :
    ∃ O, M.ind O ∧ ∀ A, M.ind A → f A ≤ f O := by
  classical
  have h : (univ.filter M.ind).Nonempty := ⟨∅,mem_filter.mpr ⟨mem_univ _,M.empty⟩⟩
  obtain ⟨O,ho,hm⟩ := exists_max_image _ f h
  exact ⟨O,(mem_filter.mp ho).2,fun A ha => hm A (mem_filter.mpr ⟨mem_univ _,ha⟩)⟩

lemma versus {c : ℝ} (h : ∀ V out, (V,out) ∈ profile t → c * V ≤ out)
    (hi : Instance M E) {b : ℕ} (hs : (t n).Safe E valueRate b M.ind)
    (A : Greedy.Sub n) (ha : M.ind A) :
    c * E.value A ≤ (t n).mean E E.value := by
  obtain ⟨O,ho,hopt⟩ := maximizer M E.value
  rcases le_total 0 c with hc|hc
  · exact (mul_le_mul_of_nonneg_left (hopt A ha) hc).trans
      (h _ _ ⟨n,M,E,O,hi,ho,hopt,rfl⟩)
  exact (mul_nonpos_of_nonpos_of_nonneg hc (hi.nn A)).trans
    (hs.range (V := E.value O) (f := E.value) (fun U hu => ⟨hi.nn U,hopt U hu⟩)).1

/-- Semantics of the exact real comparison primitive of §1.1. -/
def realLE (a b : ℝ) : Bool := decide (a ≤ b)
lemma realLE_iff (a b : ℝ) : realLE a b = true ↔ a ≤ b := by simp [realLE]

end Tight.Exec
#print axioms Tight.Exec.versus
