import WalkTree
import WalkProbe
import WalkTightRank

/-! Whenever an extreme move fixes no coordinate, its blocked direction
identifies a separating tight set. The program needs no rank queries. -/
namespace Tight.GridRound
open Finset Exec
variable {I R : Type} [DecidableEq I] [Fintype I] [Encodable I]
    {P : Finset I → Prop} {env : Env I ℝ} {q : ℕ}
    {z : Option I → ℕ} {S E : Finset (Option I)} {i j : Option I}

def divide (q : ℕ) (z : Option I → ℕ) (S E : Finset (Option I)) (i : Option I) :
    Prog I R (Fork (Option I)) :=
  if frac q z E = E then
    (probeTight q z i E).bind fun A =>
      let parts := order A (E \ A)
      .done ⟨z,S,parts.1,parts.2⟩
  else .done ⟨z,S,∅,frac q z E⟩

theorem divide_pure : (divide q z S E i (R := R)).Pure := by
  unfold divide
  split
  · exact (probeTight_pure _ _ _ _).bind fun _ => True.intro
  exact True.intro

lemma divide_safe (M : Packing.Independent P) (ht : ∀ U, env.test U = true ↔ P U)
    (w : Rate) (hz : Feasible (capacity q env.test) z) (htop : TightAt (capacity q env.test) z univ)
    (he : Zone (capacity q env.test) q z (frac q z E)) (hi : i ∈ E) (hj : j ∈ E)
    (hne : i ≠ j) (hc : ¬q ∣ z i → ¬q ∣ z j → ¬Feasible (capacity q env.test) (move z i j 1))
    (S : Finset (Option I)) :
    (divide q z S E i).Safe env w (tightCost q (Fintype.card I) w)
      (fun f => f.point = z ∧ f.marked = S ∧ Parts (capacity q env.test) q z E f.small f.large) := by
  rw [divide]
  split
  · next h =>
    rw [h] at he
    have hb := hc (he.fractional hi) (he.fractional hj)
    apply (probeTight_safe M ht q z i E w).bind (c := 0)
    rintro _ rfl
    let test := capBool q env.test
    have ht' (j : Option I) (_ : j ∈ E) : test (move z i j 1) = true ↔
        Feasible (capacity q env.test) (move z i j 1) := capBool_iff _ _ _
    have hpos (x) (hx : x ∈ E) : 0 < z x := Nat.pos_of_ne_zero fun hx' =>
      he.fractional hx (by rw [hx']; exact dvd_zero _)
    obtain ⟨W,hW,_,hA⟩ := findTight_spec (capacity_submod M ht q) hz htop hpos ht' hi
    have h1 : i ∈ findTight test z E i := mem_findTight.mpr ⟨hi,.inl rfl⟩
    have h2 : j ∉ findTight test z E i := fun h' =>
      hb ((ht' j hj).mp ((mem_findTight.mp h').2.resolve_left hne.symm))
    exact ⟨rfl,rfl,split_parts (capacity_submod M ht q) hz he hW hA ⟨i,h1⟩
      ⟨j,mem_sdiff.mpr ⟨hj,h2⟩⟩⟩
  exact ⟨rfl,rfl,shrink_parts he (by assumption)⟩

end Tight.GridRound
#print axioms Tight.GridRound.divide_safe
