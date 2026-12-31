import PackCan
import Mathlib.Data.Finset.Powerset

namespace Tight.Packing
open Finset
variable {I J : Type} [DecidableEq I] [Fintype J]
  {P : Finset I → Prop} {U : Layers I J} {A B X Z : Finset I}

def rank (test : Finset I → Bool) (S : Finset I) :=
  (S.powerset.filter (fun U => test U)).sup card

variable {test : Finset I → Bool} (ht : ∀ Y, test Y = true ↔ P Y)
include ht

lemma rank_le {k : ℕ} (h : ∀ Y, P Y → Y ⊆ Z → Y.card ≤ k) : rank test Z ≤ k := by
  apply Finset.sup_le
  intro Y hy
  obtain ⟨hz,hp⟩ := mem_filter.mp hy
  exact h Y ((ht Y).mp hp) (mem_powerset.mp hz)

lemma le_rank (ha : P A) (hs : A ⊆ Z) : A.card ≤ rank test Z :=
  le_sup (f := card) (mem_filter.mpr ⟨mem_powerset.mpr hs,(ht _).mpr ha⟩)

variable (M : Independent P)
include M

lemma layer_bound (ha : Packed P A U) (Z : Finset I) :
    (Z ∩ A).card ≤ Fintype.card J * rank test Z := by
  have h := sum_le_sum (s := univ) (fun j _ =>
    le_rank ht (M.down inter_subset_right (ha.ind j))
      (show Z ∩ U j ⊆ Z from inter_subset_left))
  simpa only [ha.tally,sum_const,card_univ,smul_eq_mul] using h

lemma rank_cut_upper (ha : Packed P A U) (hs : A ⊆ X) (Z : Finset I) :
    A.card ≤ (X \ Z).card + Fintype.card J * rank test Z := by
  have h := layer_bound ht M ha Z
  rw [inter_comm] at h
  have hd : A \ Z ⊆ X \ Z := fun _ hx =>
    mem_sdiff.mpr ⟨hs (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩
  exact (card_sdiff_add_card_inter A Z) ▸ Nat.add_le_add (card_le_card hd) h

lemma closed_tight (ha : Packed P A U) (hb : Blocked P U Z) (hg : grow test U Z = Z) :
    (Z ∩ A).card = Fintype.card J * rank test Z := by
  rw [← ha.tally]
  have he (j : J) : (Z ∩ U j).card = rank test Z :=
    le_antisymm (le_rank ht (M.down inter_subset_right (ha.ind _)) inter_subset_left)
      (rank_le ht fun _ h s => closed_max M ht ha hb hg h s j)
  simp [he]

variable [DecidableEq J] {l : List (I × J)} (hl : ∀ z, z ∈ l)
include hl

theorem rank_cut (X : Finset I) :
    ∃ Z ⊆ X, (pack test l X).1.card = (X \ Z).card + Fintype.card J * rank test Z := by
  obtain ⟨hs,ha,hm⟩ := pack_spec test l X M ht hl
  let A := (pack test l X).1
  let U := (pack test l X).2
  have hw := walk_spec M ht hl ha hs (show X \ A ⊆ X from sdiff_subset)
    (k := X.card+1) (by omega)
  cases he : walk test l U (X.card+1) (X \ A) with
  | stuck Z =>
    rw [he,Answer] at hw
    obtain ⟨hd,hz,hb,hg⟩ := hw
    have hcut : X \ Z = A \ Z := by
      ext i
      simp only [mem_sdiff]
      constructor
      · rintro ⟨hx,hn⟩
        exact ⟨Classical.byContradiction fun h' => hn (hd (mem_sdiff.mpr ⟨hx,h'⟩)),hn⟩
      exact fun h => ⟨hs h.1,h.2⟩
    refine ⟨Z,hz,?_⟩
    rw [hcut,← closed_tight ht M ha hb hg,inter_comm,card_sdiff_add_card_inter]
  | added i W =>
    rw [he,Answer] at hw
    obtain ⟨hi,hn⟩ := mem_sdiff.mp hw.1
    have hj := hm (hw.2.finish ha hn) (insert_subset hi hs)
    rw [card_insert_of_notMem hn] at hj
    exact False.elim ((Nat.lt_succ_self _).not_ge hj)

end Tight.Packing
#print axioms Tight.Packing.rank_cut
