import WalkMarks
import WalkSplit

/-! Processing the smaller part first bounds the number of pending
fractional marks by twice the binary logarithm of the ground size. -/
namespace Tight.GridRound
open Finset
variable {V : Type} [DecidableEq V] {q k : ℕ} {z y v : V → ℕ}
    {E A B S T W : Finset V} {r : Finset V → ℕ}

lemma Parts.subsets (hp : Parts r q y E A B) : A ⊆ E ∧ B ⊆ E := by
  have h : A ∪ B ⊆ E := by rw [hp.cover]; exact filter_subset _ _
  exact ⟨subset_union_left.trans h,subset_union_right.trans h⟩

lemma Parts.log_drop (hp : Parts r q y E A B) (ha : A.Nonempty) :
    Nat.log 2 A.card + 1 ≤ Nat.log 2 E.card := by
  have h := card_union_of_disjoint hp.disj
  rw [hp.cover] at h
  have hs : (frac q y E).card ≤ E.card := card_filter_le _ _
  have h₂ : A.card * 2 ≤ E.card := by have := hp.small; omega
  rw [← Nat.log_mul_base Nat.one_lt_two (card_pos.mpr ha).ne']
  exact Nat.log_mono_right h₂

theorem Room.left (h : Room q k z S E) (hl : Local E z S y T)
    (hm : (T ∩ E).card ≤ 2) (hp : Parts r q y E A B) : Room q k y T A := by
  have ha := hp.subsets.1
  refine ⟨le_trans (card_le_card ?_) hm,?_⟩
  · exact fun _ hi => mem_inter.mpr ⟨(mem_inter.mp hi).1,ha (mem_inter.mp hi).2⟩
  intro hn
  have hb : frac q y (T \ A) ⊆ frac q y T := by
    intro x hx
    obtain ⟨ht,hf⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨(mem_sdiff.mp ht).1,hf⟩
  have hc := (card_le_card hb).trans (frac_split_bound q hl.off hl.mark)
  have h₀ := h.2 (hn.mono ha)
  have h₁ := hp.log_drop hn
  omega

/-- All marks created inside A are integral on return. A fractional mark
outside B must therefore be one of the original pending marks outside E. -/
theorem Room.right (h : Room q k z S E) (hl : Local E z S y T)
    (hm : (T ∩ E).card ≤ 2) (hp : Parts r q y E A B)
    (ha : Local A y T v W) (hd : ∀ x ∈ A, q ∣ v x) : Room q k v W B := by
  have hb := hp.subsets.2
  refine ⟨le_trans (card_le_card ?_) hm,?_⟩
  · intro x hx
    obtain ⟨hw,hx⟩ := mem_inter.mp hx
    exact mem_inter.mpr ⟨(ha.mark x (disjoint_left.mp hp.disj.symm hx)).mp hw,hb hx⟩
  intro hn
  have hs : frac q v (W \ B) ⊆ frac q z (S \ E) := by
    intro x hx
    obtain ⟨hw,hf⟩ := mem_filter.mp hx
    obtain ⟨hw,hnb⟩ := mem_sdiff.mp hw
    have hna : x ∉ A := fun e => hf (hd x e)
    rw [ha.off x hna] at hf
    have hne : x ∉ E := by
      intro he
      have hu : x ∈ A ∪ B := by rw [hp.cover]; exact mem_filter.mpr ⟨he,hf⟩
      exact hnb ((mem_union.mp hu).resolve_left hna)
    rw [hl.off x hne] at hf
    exact mem_filter.mpr ⟨mem_sdiff.mpr
      ⟨(hl.mark x hne).mp ((ha.mark x hna).mp hw),hne⟩,hf⟩
  have h₀ := h.2 (hn.mono hb)
  have h₁ := Nat.log_mono_right (b := 2) hp.drops.le
  have h₂ := card_le_card hs
  omega

end Tight.GridRound
#print axioms Tight.GridRound.Room.left
#print axioms Tight.GridRound.Room.right
