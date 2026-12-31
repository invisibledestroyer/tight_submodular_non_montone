import WalkBase

/-! We never change the ground matroid. A subproblem is the fractional
part of the difference of two nested tight sets. A move local to E
preserves every sum on a cut which does not separate E. -/
namespace Tight.GridRound
open Finset
variable {V : Type} [DecidableEq V] {q : ℕ} {z y v : V → ℕ} {S T W E F : Finset V}
    {r : Finset V → ℕ}

def Zone (r : Finset V → ℕ) (q : ℕ) (z : V → ℕ) (E : Finset V) : Prop :=
  ∃ L U, L ⊆ U ∧ TightAt r z L ∧ TightAt r z U ∧ E = frac q z (U \ L)

structure Local (E : Finset V) (z : V → ℕ) (S : Finset V) (y : V → ℕ) (T : Finset V) : Prop where
  off : ∀ x, x ∉ E → y x = z x
  mark : ∀ x, x ∉ E → (x ∈ T ↔ x ∈ S)
  cut : ∀ A, E ⊆ A ∨ Disjoint E A → (∑ x ∈ A, y x) = ∑ x ∈ A, z x

omit [DecidableEq V] in
lemma Local.refl : Local E z S z S := ⟨fun _ _ => rfl,fun _ _ => Iff.rfl,fun _ _ => rfl⟩

omit [DecidableEq V] in
lemma Local.trans (h : Local E z S y T) (g : Local E y T v W) : Local E z S v W :=
  ⟨fun x hx => (g.off x hx).trans (h.off x hx),
    fun x hx => (g.mark x hx).trans (h.mark x hx),
    fun A ha => (g.cut A ha).trans (h.cut A ha)⟩

omit [DecidableEq V] in
lemma Local.mono (h : Local E z S y T) (he : E ⊆ F) : Local F z S y T :=
  ⟨fun x hx => h.off x (mt (@he x) hx),fun x hx => h.mark x (mt (@he x) hx),
    fun A ha => h.cut A (ha.imp (he.trans ·) (Disjoint.mono_left he))⟩

omit [DecidableEq V] in
lemma Local.tight (h : Local E z S y T) {A : Finset V} (ha : TightAt r z A)
    (hc : E ⊆ A ∨ Disjoint E A) : TightAt r y A := (h.cut A hc).trans ha

lemma Local.transfer {i j : V} {t : ℕ} (hi : i ∈ E) (hj : j ∈ E) (ht : t ≤ z j) :
    Local E z S (move z i j t) (insert i (insert j S)) := by
  have hx (x) (he : x ∉ E) : x ≠ i ∧ x ≠ j :=
    ⟨fun h => he (h.symm ▸ hi),fun h => he (h.symm ▸ hj)⟩
  refine ⟨fun x he => move_else (hx x he).1 (hx x he).2 _,fun x he => ?_,?_⟩
  · simp [(hx x he).1,(hx x he).2]
  intro A ha
  have h := mass_move (i := i) ht A
  rcases ha with h'|h'
  · simpa [h' hi,h' hj] using h
  simpa [disjoint_left.mp h' hi,disjoint_left.mp h' hj] using h

lemma Zone.fractional (h : Zone r q z E) {x : V} (hx : x ∈ E) : ¬q ∣ z x := by
  obtain ⟨_,_,_,_,_,rfl⟩ := h
  exact (mem_filter.mp hx).2

lemma Zone.part (h : Zone r q z E) (hc : Local E z S y T) :
    Zone r q y (frac q y E) := by
  obtain ⟨L,U,hlu,hl,hu,rfl⟩ := h
  have hL : Disjoint (frac q z (U \ L)) L := disjoint_left.mpr fun _ hi =>
    (mem_sdiff.mp (mem_filter.mp hi).1).2
  refine ⟨L,U,hlu,hc.tight hl (.inr hL),hc.tight hu (.inl
    (fun _ hi => (mem_sdiff.mp (mem_filter.mp hi).1).1)),?_⟩
  ext i
  simp only [frac,mem_filter]
  constructor
  · exact fun h => ⟨h.1.1,h.2⟩
  rintro ⟨hi,hf⟩
  refine ⟨⟨hi,?_⟩,hf⟩
  intro hd
  rw [hc.off i (fun hh => (mem_filter.mp hh).2 hd)] at hf
  exact hf hd

lemma Zone.divisible (h : Zone r q z E) (hr : ∀ A, q ∣ r A) :
    q ∣ ∑ i ∈ E, z i := by
  obtain ⟨L,U,hlu,hl,hu,rfl⟩ := h
  have hl' : q ∣ ∑ i ∈ L, z i := hl.symm ▸ hr L
  have hu' : q ∣ ∑ i ∈ U, z i := hu.symm ▸ hr U
  rw [← sum_sdiff hlu] at hu'
  have hd := (Nat.dvd_add_iff_left hl').mpr hu'
  let B := U \ L
  have hs : frac q z B ⊆ B := filter_subset _ _
  have hh : q ∣ ∑ i ∈ B \ frac q z B, z i := by
    apply dvd_sum
    intro i hi
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hi
    exact of_not_not fun h' => h2 (mem_filter.mpr ⟨h1,h'⟩)
  apply (Nat.dvd_add_iff_right hh).mpr
  rw [sum_sdiff hs]
  exact hd

lemma Zone.two (h : Zone r q z E) (hr : ∀ A, q ∣ r A) (he : E.Nonempty) :
    1 < E.card := by
  by_contra! hh
  obtain ⟨i,rfl⟩ := card_eq_one.mp (le_antisymm hh (card_pos.mpr he))
  exact h.fractional (mem_singleton_self i) (by simpa using h.divisible hr)

end Tight.GridRound
#print axioms Tight.GridRound.Zone.two
