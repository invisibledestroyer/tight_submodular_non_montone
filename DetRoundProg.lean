import DetRoundWalkProg

/-! A deterministic rounding oracle program taking a convex decomposition
and a finite associated distribution. All costs are worst-case path bounds. -/
namespace Tight.DetRound
open Exec Finset Packing Sampling Compare
variable {I R Ω : Type} [DecidableEq I] [Fintype Ω] [Encodable Ω] [Field R]
    (le : R → R → Bool) (p : Ω → ℚ) (Z : Ω → Finset I)
    (test : Finset I → Bool) (cmp : Comparator I) (l : List I)

def FoldCap (k : ℕ) : Mixture I → ℚ → Finset I → Finset I → Prop
  | [], _, _, _ => True
  | (b,B)::L, a, A, S =>
    let (U,T) := walk test cmp l L a b l.length A B S
    WalkCap test cmp l L a b k l.length A B S ∧ FoldCap k L (a+b) U T

def Cap (k : ℕ) : Mixture I → Prop
  | [] => True
  | (a,A)::L => FoldCap test cmp l k L a A ∅

theorem cap_all [Fintype I] (L : Mixture I) :
    Cap test cmp l (Fintype.card I) L := by
  suffices ∀ (K : Mixture I) a A S, FoldCap test cmp l (Fintype.card I) K a A S by
    cases L with
    | nil => trivial
    | cons z L => exact this L z.1 z.2 ∅
  intro K
  induction K with
  | nil => exact fun _ _ _ => True.intro
  | cons z K ih =>
    rcases z with ⟨b,B⟩
    intro a A S
    rw [FoldCap]
    exact ⟨walkCap_all _ _ _ _ _ _ _ _ _ _,ih _ _ _⟩

def foldProg : Mixture I → ℚ → Finset I → Finset I → Prog I R (Finset I)
  | [], _, A, _ => .done A
  | (b,B)::L, a, A, S =>
    (walkProg le p Z l L a b l.length A B S).bind fun ⟨U,T⟩ =>
      foldProg L (a+b) U T

def algorithmProg : Mixture I → Prog I R (Finset I)
  | [] => .done ∅
  | (a,A)::L => foldProg le p Z l L a A ∅

def roundProg (L : Mixture I) : Prog I R (Finset I) :=
  algorithmProg le p Z l (refineMix (margQ p Z) l L)

theorem algorithm_pure (L : Mixture I) : (algorithmProg le p Z l L).Pure := by
  suffices ∀ (K : Mixture I) a A S, (foldProg le p Z l K a A S).Pure by
    cases L with
    | nil => trivial
    | cons z L => exact this L z.1 z.2 ∅
  intro K
  induction K with
  | nil => exact fun _ _ _ => True.intro
  | cons z K ih =>
    rcases z with ⟨b,B⟩
    intro a A S
    rw [foldProg]
    exact (walk_pure le p Z l K a b l.length A B S).bind fun _ => ih _ _ _

theorem round_pure (L : Mixture I) : (roundProg le p Z l L).Pure :=
  algorithm_pure _ _ _ _ _

def budget (t n d k : ℕ) (w : Rate) : ℕ := (t-1) * (n * moveCost n d k w)

theorem algorithm_safe (E : Env I R) (w : Rate) (hl : l.Nodup)
    {k : ℕ} {L : Mixture I} (hc : Cap E.test (compare le p Z l E.value) l k L) :
    (algorithmProg le p Z l L).Safe E w (budget L.length l.length (Fintype.card Ω) k w)
      (· = algorithm E.test (compare le p Z l E.value) l L) := by
  cases L with
  | nil => rfl
  | cons z L =>
    rcases z with ⟨a,A⟩
    rw [algorithmProg,algorithm,budget,List.length_cons,Nat.add_sub_cancel]
    rw [Cap] at hc
    generalize h : (∅ : Finset I) = S at hc ⊢
    clear h
    induction L generalizing a A S with
    | nil => rfl
    | cons z L ih =>
      rcases z with ⟨b,B⟩
      rw [FoldCap] at hc
      rw [foldProg,fold,List.length_cons,Nat.succ_mul,Nat.add_comm]
      apply (walk_safe le p Z l L a b E w hl hc.1).bind
      rintro _ rfl
      exact ih _ _ _ hc.2

variable [Fintype I] {p Z l} {P : Finset I → Prop} {L : Mixture I}
    {rel : ℝ → ℝ → Bool} (E : Env I ℝ) (w : Rate)

/-- Correctness and query budget under a cap on the actual execution path. -/
theorem round_safe (M : Independent P) (ht : ∀ U, E.test U = true ↔ P U)
    (hle : ∀ x y, rel x y = true ↔ x ≤ y) (hl : Full l) (hf : Submodular E.value)
    (hn : ∀ o, 0 ≤ p o) (hu : ∑ o, p o = 1)
    (hc : Associated (fun o => (p o:ℝ)) Z)
    (hL : Valid P L) (hs : total L = 1) (hm : ∀ i, margQ p Z i ≤ coord L i)
    {k : ℕ} (hk : Cap E.test (compare rel p Z l E.value) l k (refineMix (margQ p Z) l L)) :
    (roundProg rel p Z l L).Safe E w
      (budget (refineMix (margQ p Z) l L).length l.length (Fintype.card Ω) k w)
      (fun U => P U ∧ (∑ o, (p o:ℝ)*E.value (Z o)) ≤ E.value U) := by
  apply (algorithm_safe rel p Z l E w hl.1 hk).mono le_rfl
  rintro _ rfl
  exact round_spec M ht hle hl hf hn hu hc hL hs hm

/-- Unconditional deterministic query guarantee. The width here is only
bounded by the ground size, so the value-query term can be exponential. -/
theorem round_safe_all (M : Independent P) (ht : ∀ U, E.test U = true ↔ P U)
    (hle : ∀ x y, rel x y = true ↔ x ≤ y) (hl : Full l) (hf : Submodular E.value)
    (hn : ∀ o, 0 ≤ p o) (hu : ∑ o, p o = 1)
    (hc : Associated (fun o => (p o:ℝ)) Z)
    (hL : Valid P L) (hs : total L = 1) (hm : ∀ i, margQ p Z i ≤ coord L i) :
    (roundProg rel p Z l L).Safe E w
      (budget (refineMix (margQ p Z) l L).length l.length (Fintype.card Ω) (Fintype.card I) w)
      (fun U => P U ∧ (∑ o, (p o:ℝ)*E.value (Z o)) ≤ E.value U) :=
  round_safe E w M ht hle hl hf hn hu hc hL hs hm (cap_all _ _ _ _)

open Exec.Major

theorem major_budget {t D k : ℕ → ℕ} (ht : Major t) (hD : Major D) (c : ℕ)
    (hk : ∀ n, k n ≤ 2 + 2 * (Nat.log 2 (2*n) + c)) :
    Major (fun n => budget (t n) n (D n) (k n) w) := by
  have ht' : Major (fun n => t n - 1) := ht.le fun _ => Nat.sub_le _ _
  have hmc : Major (fun n => compareCost (D n) (k n) w) := by
    apply ((const 2).mul ((major_endpoint hD c hk).mul (const w.value))).le
    intro n
    simp [compareCost,mul_assoc]
  exact ht'.mul (size.mul (((const w.test).add (size.mul (const (w.test+w.test)))).add hmc))

end Tight.DetRound
#print axioms Tight.DetRound.round_pure
#print axioms Tight.DetRound.round_safe
#print axioms Tight.DetRound.round_safe_all
#print axioms Tight.DetRound.major_budget
