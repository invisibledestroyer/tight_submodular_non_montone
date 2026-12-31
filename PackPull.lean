import PackLayers

namespace Tight.Packing
open Finset
variable {I J : Type} [DecidableEq I] [DecidableEq J] [Fintype J]
  {P : Finset I → Prop} {A D F : Finset I} {U W : Layers I J} {u v : I} {j : J}

def replace (W : Layers I J) (u v : I) (j : J) : Layers I J :=
  Function.update W j (insert u ((W j).erase v))

lemma Extra.pull (h : Extra P U F v W) (hDF : D ⊆ F)
    (hu : u ∈ D) (hv : v ∈ F) (ho : v ∉ D) (hu' : u ∉ U j) (hv' : v ∈ U j)
    (hp : P (insert u ((W j).erase v))) :
    Extra P U D u (replace W u v j) := by
  have hne : u ≠ v := fun he => ho (he ▸ hu)
  have hin := h.keep j v hv hv'
  have hout : u ∉ W j := fun hg => hu' (h.fresh j u (hDF hu) hne hg)
  unfold replace
  constructor
  · intro k
    by_cases he : k = j
    · subst k; rwa [Function.update_self]
    rw [Function.update_of_ne he]
    exact h.ind _
  · intro x
    have he := copies_update W j (insert u ((W j).erase v)) x
    rw [h.count] at he
    by_cases hx : x = u
    · subst x; simp [hne,hout] at he ⊢; exact he
    by_cases hy : x = v
    · subst x; simp [hx,hin] at he ⊢; exact he
    simp [hx,hy] at he ⊢
    exact he
  · intro k x hx hh
    have hx' := h.keep k x (hDF hx) hh
    by_cases he : k = j
    · subst k
      rw [Function.update_self]
      exact mem_insert_of_mem (mem_erase.mpr ⟨fun e => ho (e ▸ hx),hx'⟩)
    rwa [Function.update_of_ne he]
  intro k x hx hx' hw
  apply h.fresh k x (hDF hx) (fun e => ho (e ▸ hx))
  by_cases he : k = j
  · subst k
    rw [Function.update_self] at hw
    exact mem_of_mem_erase ((mem_insert.mp hw).resolve_left hx')
  rwa [Function.update_of_ne he] at hw

lemma pull_arc (M : Independent P) {test : Finset I → Bool}
    (ht : ∀ X, test X = true ↔ P X) (ha : Packed P A U)
    (h : Extra P U F v W) (hDF : D ⊆ F) (hu : u ∈ D) (ho : v ∉ D)
    (hu' : u ∉ U j) (hn : ¬P (insert u (U j)))
    (hc : exchangeSet test (U j) u ⊆ F) (he : v ∈ exchangeSet test (U j) u) :
    Extra P U D u (replace W u v j) := by
  apply h.pull hDF hu (hc he) ho hu' ((Independent.mem_exchange ht).mp he).1
  apply M.survive ht (ha.ind _) hn (h.ind _) _ he
  intro x hx
  exact h.keep _ _ (hc hx) ((Independent.mem_exchange ht).mp hx).1

end Tight.Packing
#print axioms Tight.Packing.pull_arc
