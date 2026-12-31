import StageHull

/-! Finite local search in §6.4. Different assignments outside W may
represent the same coloring. Only the final independent set is tested. -/
namespace Tight.LocalMoves
open Finset Tight.Packing

structure State (I C : Type) where
  W : Finset I
  c : I → C

abbrev Move (I C : Type) := Option I × Option (I × C)

variable {I C R : Type} [DecidableEq I]

instance [Fintype I] [Fintype C] : Fintype (State I C) :=
  Fintype.ofEquiv (Finset I × (I → C))
    ⟨fun x => ⟨x.1,x.2⟩,fun s => (s.W,s.c),fun _ => rfl,fun _ => rfl⟩

def start (c₀ : C) : State I C := ⟨∅,fun _ => c₀⟩

def left (s : State I C) : Option I → Finset I
  | none => s.W
  | some z => s.W.erase z

def fresh (s : State I C) (m : Move I C) : Bool :=
  match m.2 with
  | none => true
  | some (i,_) => decide (i ∉ left s m.1)

def after (s : State I C) (m : Move I C) : State I C :=
  match m.2 with
  | none => ⟨left s m.1,s.c⟩
  | some (i,k) => ⟨insert i (left s m.1),Function.update s.c i k⟩

/-- This includes reinsertion in a different color. A partner z outside
W denotes the move with no deletion. -/
structure Stable (P : Finset I → Prop) (Φ : State I C → ℝ) (ℓ : ℝ)
    (s : State I C) : Prop where
  legal : P s.W
  erase : ∀ z, Φ ⟨s.W.erase z,s.c⟩ - Φ s ≤ ℓ
  add : ∀ i k, i ∉ s.W → P (insert i s.W) →
      Φ ⟨insert i s.W,Function.update s.c i k⟩ - Φ s ≤ ℓ
  put : ∀ z i k, i ∉ s.W.erase z → P (insert i (s.W.erase z)) →
      Φ ⟨insert i (s.W.erase z),Function.update s.c i k⟩ - Φ s ≤ ℓ

section Compute
variable [Sub R] (test : Finset I → Bool) (Φ : State I C → R)
    (le : R → R → Bool) (ℓ : R)

def accept (s : State I C) (m : Move I C) : Bool :=
  fresh s m && test (after s m).W && !le (Φ (after s m)-Φ s) ℓ

variable [Fintype I] [Fintype C] [Encodable I] [Encodable C]

def moves (I C : Type) [Fintype I] [Fintype C] [Encodable I] [Encodable C] :=
  Encodable.sortedUniv (Move I C)

def walk : ℕ → State I C → State I C
  | 0,s => s
  | fuel+1,s =>
      match (moves I C).find? (accept test Φ le ℓ s) with
      | none => s
      | some m => walk fuel (after s m)

def run (fuel : ℕ) (c₀ : C) : State I C := walk test Φ le ℓ fuel (start c₀)

end Compute

variable {P : Finset I → Prop} {test : Finset I → Bool}
    {Φ : State I C → ℝ} {le : ℝ → ℝ → Bool} {ℓ : ℝ}
    (M : Independent P) (ht : ∀ A, test A = true ↔ P A)
    (hc : ∀ x y, le x y = true ↔ x ≤ y)

include ht hc in
lemma accept_iff (s : State I C) (m : Move I C) :
    accept test Φ le ℓ s m = true ↔
    (fresh s m = true ∧ P (after s m).W) ∧ ℓ < Φ (after s m) - Φ s := by
  simp [accept,ht,← not_le,← hc]

variable [Fintype I] [Fintype C] [Encodable I] [Encodable C]

lemma moves_length : (moves I C).length =
    (Fintype.card I + 1) * (Fintype.card I * Fintype.card C + 1) := by
  classical
  have h := List.toFinset_card_of_nodup (Encodable.sortedUniv_nodup (Move I C))
  simpa [moves,Move,Fintype.card_option] using h.symm

include M ht hc

lemma stopped {s : State I C} (hs : P s.W)
    (h : (moves I C).find? (accept test Φ le ℓ s) = none) :
    Stable P Φ ℓ s := by
  have bound (m : Move I C) (hf : fresh s m = true) (hp : P (after s m).W) :
      Φ (after s m) - Φ s ≤ ℓ := by
    apply le_of_not_gt
    intro hi
    exact List.find?_eq_none.mp h m (Encodable.mem_sortedUniv _)
      ((accept_iff ht hc s m).mpr ⟨⟨hf,hp⟩,hi⟩)
  exact ⟨hs,fun z => bound (some z,none) rfl (M.down (erase_subset _ _) hs),
    fun i k hi hp => bound (none,some (i,k)) (decide_eq_true hi) hp,
    fun z i k hi hp => bound (some z,some (i,k)) (decide_eq_true hi) hp⟩

theorem walk_spec {U : ℝ} (hu : ∀ s, P s.W → Φ s ≤ U)
    (fuel : ℕ) (s : State I C) (hs : P s.W) (hb : U < Φ s + fuel*ℓ) :
    Stable P Φ ℓ (walk test Φ le ℓ fuel s) := by
  induction fuel generalizing s with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,add_zero] at hb
    exact (hb.not_ge (hu s hs)).elim
  | succ n ih =>
    rw [walk]
    cases h : (moves I C).find? (accept test Φ le ℓ s) with
    | none => exact stopped M ht hc hs h
    | some m =>
      obtain ⟨⟨_,hp⟩,hi⟩ := (accept_iff ht hc s m).mp (List.find?_some h)
      exact ih _ hp (by push_cast at hb; linarith only [hb,hi])

theorem run_spec {U : ℝ} (hu : ∀ s, P s.W → Φ s ≤ U)
    (fuel : ℕ) (c₀ : C) (h0 : 0 ≤ Φ (start c₀)) (hb : U < fuel*ℓ) :
    Stable P Φ ℓ (run test Φ le ℓ fuel c₀) :=
  walk_spec M ht hc hu _ _ M.empty (hb.trans_le (le_add_of_nonneg_left h0))

end Tight.LocalMoves

#print axioms Tight.LocalMoves.moves_length
#print axioms Tight.LocalMoves.run_spec
