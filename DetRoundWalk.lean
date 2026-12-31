import DetRoundStep

/-! Deterministic rounding by merging two feasible layers at a time.
The comparison procedure evaluates each endpoint under the global law. -/
namespace Tight.DetRound
open Finset Sampling Compare Packing

abbrev Comparator (I : Type) := Finset I → Mixture I → Mixture I → Bool

variable {I Ω : Type} [DecidableEq I] (test : Finset I → Bool)
    (cmp : Comparator I) (l : List I)

def walk (L : Mixture I) (a b : ℚ) : ℕ → Finset I → Finset I → Finset I → Finset I × Finset I
  | 0, A, _, S => (A,S)
  | k+1, A, B, S =>
    if A = B then (A,S) else
    let (C,D) := proposal test l A B
    let T := mark S A B C D
    if cmp T ((a,C)::(b,B)::L) ((a,A)::(b,D)::L) then walk L a b k A D T
    else walk L a b k C B T

def fold : Mixture I → ℚ → Finset I → Finset I → Finset I
  | [], _, A, _ => A
  | (b,B)::L, a, A, S =>
    let (U,T) := walk test cmp l L a b l.length A B S
    fold L (a+b) U T

def algorithm : Mixture I → Finset I
  | [] => ∅
  | (a,A)::L => fold test cmp l L a A ∅

variable [Fintype Ω] {μ : Ω → ℝ} {Z : Ω → Finset I}
  {P : Finset I → Prop} {f : Finset I → ℝ}
  {test : Finset I → Bool} {cmp : Comparator I} {l : List I}

def Exact (cmp : Comparator I) (μ : Ω → ℝ) (Z : Ω → Finset I) (l : List I)
    (f : Finset I → ℝ) : Prop :=
  ∀ S L K, cmp S L K = true ↔ score μ Z l f S (vector L) ≤ score μ Z l f S (vector K)

variable (M : Independent P) (ht : ∀ U, test U = true ↔ P U)
    (hl : Full l) (hf : Submodular f) (hμ : ∀ o, 0 ≤ μ o)
    (hc : Associated μ Z) (he : Exact cmp μ Z l f)
    {S A B : Finset I} {a b : ℚ} {L : Mixture I} {k : ℕ}
include M ht hl hf hμ hc he

theorem walk_spec (ha : 0 < a) (hb : 0 < b)
    (hz : ∀ X Y, P X → P Y → ProbVec (pair (vector L) a b X Y))
    (hA : P A) (hB : P B) (hk : (diff A B).card ≤ k)
    (hm : Untouched μ Z S (pair (vector L) a b A B)) :
    let o := walk test cmp l L a b k A B S
    P o.1 ∧ Untouched μ Z o.2 (pair (vector L) a b o.1 o.1) ∧
    score μ Z l f S (pair (vector L) a b A B) ≤
      score μ Z l f o.2 (pair (vector L) a b o.1 o.1) := by
  induction k generalizing A B S with
  | zero =>
    have h := diff_zero (Nat.eq_zero_of_le_zero hk)
    subst B
    exact ⟨hA,hm,le_rfl⟩
  | succ k ih =>
    by_cases hn : A = B
    · subst B
      simp only [walk,↓reduceIte]
      exact ⟨hA,hm,le_rfl⟩
    obtain ⟨h,hC,hD⟩ := proposal_spec test l A B M ht hl.2 hA hB hn
    let C := (proposal test l A B).1
    let D := (proposal test l A B).2
    let T := mark S A B C D
    have ha' : (0:ℝ) < a := by exact_mod_cast ha
    have hb' : (0:ℝ) < b := by exact_mod_cast hb
    have hs := endpoint hl hf hμ hc h ha' hb' (hz A B hA hB) hm
    have hx := untouched_move (C := C) (D := D) hm
    have hc' := he T ((a,C)::(b,B)::L) ((a,A)::(b,D)::L)
    rw [vector_pair,vector_pair] at hc'
    rw [walk,if_neg hn]
    dsimp only
    split
    · rename_i hle
      have ih' := ih hA hD (Nat.le_of_lt_succ (h.right.trans_le hk)) hx.2
      rw [max_eq_right (hc'.mp hle)] at hs
      exact ⟨ih'.1,ih'.2.1,hs.trans ih'.2.2⟩
    rename_i hle
    have ih' := ih hC hB (Nat.le_of_lt_succ (h.left.trans_le hk)) hx.1
    rw [max_eq_left (le_of_not_ge (mt hc'.mpr hle))] at hs
    exact ⟨ih'.1,ih'.2.1,hs.trans ih'.2.2⟩

variable [Fintype I] (hu : ∑ o, μ o = 1)
include hu

theorem fold_spec (ha : 0 < a) (hA : P A) (hL : Valid P L) (hs : a + total L = 1)
    (hm : Untouched μ Z S (vector ((a,A)::L))) :
    P (fold test cmp l L a A S) ∧
    score μ Z l f S (vector ((a,A)::L)) ≤ f (fold test cmp l L a A S) := by
  induction L generalizing a A S with
  | nil =>
    simp only [total,add_zero] at hs
    subst a
    have eq : vector [(1,A)] = vertex A := by
      ext i
      rw [vector_cons]
      simp [vector,coord]
    rw [eq] at hm ⊢
    refine ⟨hA,(detach hl hf hc (vertex_prob A) hm (subset_univ _)).trans_eq ?_⟩
    have hsub : A ⊆ l.toFinset := fun i _ => List.mem_toFinset.mpr (hl.2 i)
    rw [score_full hu,at_vertex,inter_eq_right.mpr hsub,fold]
  | cons z L ih =>
    rcases z with ⟨b,B⟩
    obtain ⟨hb,hB,hL⟩ := valid_cons.mp hL
    rw [total,← add_assoc] at hs
    have hz (X Y : Finset I) (hX : P X) (hY : P Y) :
        ProbVec (pair (vector L) a b X Y) := by
      rw [← vector_pair]
      exact Valid.prob (valid_cons.mpr ⟨ha,hX,valid_cons.mpr ⟨hb,hY,hL⟩⟩)
        (by rw [total,total,← add_assoc,hs])
    rw [vector_pair] at hm ⊢
    have hw := walk_spec M ht hl hf hμ hc he ha hb hz hA hB (diff_bound hl.2 A B) hm
    dsimp only at hw
    rw [← vector_merge] at hw
    have ih' := ih (add_pos ha hb) hw.1 hL hs hw.2.1
    rw [fold]
    exact ⟨ih'.1,hw.2.2.trans ih'.2⟩

theorem algorithm_spec (hL : Valid P L) (hs : total L = 1)
    (hm : ∀ i, marginal μ Z i = vector L i) :
    P (algorithm test cmp l L) ∧
      (∑ w, μ w * f (Z w)) ≤ f (algorithm test cmp l L) := by
  cases L with
  | nil => simp [total] at hs
  | cons z L =>
    rcases z with ⟨a,A⟩
    obtain ⟨ha,hA,hL⟩ := valid_cons.mp hL
    have hx := fold_spec M ht hl hf hμ hc he hu ha hA hL hs
      (S := ∅) (fun i _ => hm i)
    rw [score_empty hl] at hx
    exact hx

end Tight.DetRound
#print axioms Tight.DetRound.walk_spec
#print axioms Tight.DetRound.fold_spec
#print axioms Tight.DetRound.algorithm_spec
