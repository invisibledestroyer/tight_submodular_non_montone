import PackGrow

namespace Tight.Packing
open Finset
variable {I J : Type} [DecidableEq I] [Fintype J] [DecidableEq J]

inductive PathResult (I J : Type) where
  | stuck (D : Finset I)
  | added (i : I) (W : Layers I J)

def walk (test : Finset I → Bool) (l : List (I × J)) (U : Layers I J) :
    ℕ → Finset I → PathResult I J
  | 0, D => .stuck D
  | k+1, D =>
    match l.find? (accepts test U D) with
    | some (x,j) => .added x (Function.update U j (insert x (U j)))
    | none =>
      let F := grow test U D
      if F = D then .stuck D else
      match walk test l U k F with
      | .stuck Z => .stuck Z
      | .added v W =>
        if v ∈ D then .added v W else
        match l.find? (reaches test U D v) with
        | none => .stuck D
        | some (u,j) => .added u (replace W u v j)

variable {P : Finset I → Prop} {test : Finset I → Bool} {U : Layers I J}
    {D A X : Finset I} {l : List (I × J)} {k : ℕ}

def Answer (P : Finset I → Prop) (test : Finset I → Bool) (U : Layers I J)
    (X D : Finset I) : PathResult I J → Prop
  | .stuck Z => D ⊆ Z ∧ Z ⊆ X ∧ Blocked P U Z ∧ grow test U Z = Z
  | .added i W => i ∈ D ∧ Extra P U D i W

theorem walk_spec (M : Independent P) (ht : ∀ Y, test Y = true ↔ P Y)
    (hl : ∀ z, z ∈ l) (ha : Packed P A U) (hs : A ⊆ X)
    (hd : D ⊆ X) (hk : X.card < D.card+k) :
    Answer P test U X D (walk test l U k D) := by
  induction k generalizing D with
  | zero => exact False.elim (hk.not_ge (card_le_card hd))
  | succ k ih =>
    rw [walk]
    cases he : l.find? (accepts test U D) with
    | some z =>
      obtain ⟨x,j⟩ := z
      have hc := List.find?_some he
      simp only [accepts,Bool.and_eq_true,decide_eq_true_eq,ht] at hc
      exact ⟨hc.1.1,sink_extra ha D hc.1.2 hc.2⟩
    | none =>
      have hb := blocked_of_none ht hl he
      dsimp only
      split
      · rename_i hg
        exact ⟨Subset.rfl,hd,hb,hg⟩
      rename_i hn
      have hi := grow_in test U D
      have hh := card_lt_card (show D ⊂ grow test U D from
        ⟨hi,fun h => hn (Subset.antisymm h hi)⟩)
      have hw := ih (grow_inside (test := test) ha hs hd) (by omega)
      cases hz : walk test l U k (grow test U D) with
      | stuck Z =>
        rw [hz,Answer] at hw
        exact ⟨hi.trans hw.1,hw.2⟩
      | added v W =>
        rw [hz,Answer] at hw
        dsimp only
        split
        · rename_i hv
          exact ⟨hv,hw.2.ind,hw.2.count,
            fun j x hx => hw.2.keep j x (hi hx),
            fun j x hx => hw.2.fresh j x (hi hx)⟩
        rename_i ho
        cases hp : l.find? (reaches test U D v) with
        | none => exact (pred_exists hl hw.1 ho hp).elim
        | some z =>
          obtain ⟨u,j⟩ := z
          have hr := List.find?_some hp
          simp only [reaches,decide_eq_true_eq] at hr
          obtain ⟨hu,hn',hc⟩ := hr
          exact ⟨hu,pull_arc M ht ha hw.2 hi hu ho hn' (hb u hu j hn')
            (reaches_in hu hn') hc⟩

end Tight.Packing
#print axioms Tight.Packing.walk_spec
