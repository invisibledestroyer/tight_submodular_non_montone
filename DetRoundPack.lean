import DetRoundProg

/-! A deterministic oracle wrapper around Packing.pack. Every augmentation
precomputes all insertion and exchange tests for its fixed layer vector. -/
namespace Tight.DetRound
open Exec Finset Packing
variable {I J G R : Type} [DecidableEq I] [DecidableEq G]

def learn (π : I → G) : List (Finset I) → Prog G R (Finset I → Bool)
  | [] => .done (fun _ => false)
  | A::l => .check (A.image π) fun b =>
    (learn π l).bind fun t => .done (Function.update t A
      (decide ((A.image π).card = A.card) && b))

theorem learn_pure (π : I → G) (l : List (Finset I)) :
    (learn π l (R := R)).Pure := by
  induction l with
  | nil => trivial
  | cons A l ih =>
    rw [learn]
    intro b
    exact ih.bind fun _ => True.intro

theorem learn_safe (π : I → G) (l : List (Finset I)) (E : Env G R) (w : Rate) :
    (learn π l).Safe E w (l.length * w.test) (fun t =>
      ∀ A ∈ l, t A = singleTest π E.test A) := by
  induction l with
  | nil => simp [learn,Prog.Safe]
  | cons A l ih =>
    rw [learn,Prog.Safe,List.length_cons,Nat.succ_mul,Nat.add_comm,Nat.add_sub_cancel_left]
    refine ⟨Nat.le_add_right _ _,ih.bind (c := 0) ?_⟩
    intro t ht B hB
    by_cases h : B = A
    · subst B
      rw [Function.update_self]
      rfl
    rw [Function.update_of_ne h]
    exact ht B ((List.mem_cons.mp hB).resolve_left h)

variable [DecidableEq J] [Fintype I] [Fintype J] [Encodable I] [Encodable J]

def frontier (U : Layers I J) : List (Finset I) :=
  (Encodable.sortedUniv (I × J × Option I)).map fun ⟨i,j,v⟩ =>
    insert i (match v with | none => U j | some x => (U j).erase x)

omit [DecidableEq J] in
lemma frontier_length (U : Layers I J) :
    (frontier U).length = Fintype.card I * (Fintype.card J * (Fintype.card I+1)) := by
  simp [frontier,Fintype.card_prod,Fintype.card_option]

theorem walk_agree (U : Layers I J) {t u : Finset I → Bool}
    (h : ∀ A ∈ frontier U, t A = u A)
    (l : List (I × J)) (k : ℕ) (D : Finset I) :
    Packing.walk t l U k D = Packing.walk u l U k D := by
  have ht (i : I) (j : J) : t (insert i (U j)) = u (insert i (U j)) :=
    h _ (List.mem_map.mpr ⟨(i,j,none),Encodable.mem_sortedUniv _,rfl⟩)
  have he (i : I) (j : J) (x : I) :
      t (insert i ((U j).erase x)) = u (insert i ((U j).erase x)) :=
    h _ (List.mem_map.mpr ⟨(i,j,some x),Encodable.mem_sortedUniv _,rfl⟩)
  have ha (S : Finset I) : accepts t U S = accepts u U S := by
    funext z
    simp [accepts,ht]
  have hc (i : I) (j : J) : exchangeSet t (U j) i = exchangeSet u (U j) i := by
    ext x
    simp [exchangeSet,he]
  have hg (S : Finset I) : grow t U S = grow u U S := by
    ext x
    simp only [mem_grow,hc]
  have hr (S : Finset I) (v : I) : reaches t U S v = reaches u U S v := by
    funext z
    simp [reaches,hc]
  induction k generalizing D with
  | zero => rfl
  | succ k ih =>
    rw [Packing.walk,Packing.walk,ha,hg]
    simp only [ih,hr]

variable (π : I → G) (l : List (I × J)) (X : Finset I)

def fillProg : ℕ → Finset I → Layers I J → Prog G R (Finset I × Layers I J)
  | 0, A, U => .done (A,U)
  | k+1, A, U =>
    (learn π (frontier U)).bind fun test =>
      match Packing.walk test l U (X.card+1) (X \ A) with
      | .stuck _ => .done (A,U)
      | .added i W => fillProg k (insert i A) W

def packProg : Prog G R (Finset I × Layers I J) :=
  fillProg π l X X.card ∅ (fun _ => ∅)

theorem pack_pure : (packProg π l X (R := R)).Pure := by
  suffices ∀ k A U, (fillProg π l X (R := R) k A U).Pure from this _ _ _
  intro k
  induction k with
  | zero => exact fun _ _ => True.intro
  | succ k ih =>
    intro A U
    rw [fillProg]
    apply (learn_pure π (frontier U)).bind
    intro test
    split
    · trivial
    apply ih

def packCost (m d : ℕ) (w : Rate) : ℕ := m * (m * (d * (m+1)) * w.test)

theorem pack_safe (E : Env G R) (w : Rate) :
    (packProg π l X).Safe E w (packCost (Fintype.card I) (Fintype.card J) w)
      (· = pack (singleTest π E.test) l X) := by
  let cost := Fintype.card I * (Fintype.card J * (Fintype.card I+1)) * w.test
  have h (k : ℕ) (A : Finset I) (U : Layers I J) :
      (fillProg π l X k A U).Safe E w (k*cost)
        (· = fill (singleTest π E.test) l X k A U) := by
    induction k generalizing A U with
    | zero => rfl
    | succ k ih =>
      rw [fillProg,fill,Nat.succ_mul,Nat.add_comm (k * cost) cost]
      have hq := learn_safe π (frontier U) E w
      rw [frontier_length] at hq
      apply hq.bind
      intro t ht
      rw [walk_agree U ht]
      cases Packing.walk (singleTest π E.test) l U (X.card+1) (X \ A)
      · rfl
      apply ih
  exact (h X.card ∅ (fun _ => ∅)).mono (Nat.mul_le_mul_right _ (card_le_univ _)) (fun _ => id)

end Tight.DetRound
#print axioms Tight.DetRound.walk_agree
#print axioms Tight.DetRound.pack_pure
#print axioms Tight.DetRound.pack_safe
