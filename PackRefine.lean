import PackRemove
import PackRound
import ProductAverage

namespace Tight.Packing
open Tight.Sampling Tight.Exec Tight.Compare Tight.FiniteLP
variable {I R : Type} [DecidableEq I] {P : Finset I → Prop}

def refineMix (y : I → ℚ) : List I → Mixture I → Mixture I
  | [], L => L
  | i::l, L => refineMix y l (removeMass i L (coord L i - y i))

variable {l : List I} {L : Mixture I} {y : I → ℚ} (M : Independent P)
include M

lemma refine_spec (l : List I) (h : Valid P L) (hy : ∀ e, 0 ≤ y e ∧ y e ≤ coord L e) :
    Valid P (refineMix y l L) ∧ total (refineMix y l L) = total L ∧
    (refineMix y l L).length ≤ L.length + l.length ∧
    ∀ e, coord (refineMix y l L) e = if e ∈ l then y e else coord L e := by
  induction l generalizing L with
  | nil => simp [refineMix,h]
  | cons i l ih =>
    obtain ⟨hv,ht,hl,he⟩ := remove_spec M i h (sub_nonneg.mpr (hy i).2)
      (sub_le_self _ (hy i).1)
    have hx (e : I) : coord (removeMass i L (coord L i-y i)) e =
        if e = i then y e else coord L e := by
      rw [he]
      by_cases h' : e = i <;> simp [h']
    obtain ⟨hv',ht',hl',he'⟩ := ih hv (by
      intro e
      rw [hx]
      exact ⟨(hy e).1,by split; exact le_rfl; exact (hy e).2⟩)
    rw [refineMix,List.length_cons]
    refine ⟨hv',ht'.trans ht,by omega,?_⟩
    intro e
    rw [he',hx]
    by_cases h' : e ∈ l <;> simp [h']

omit M in
def rounding (l : List I) (L : Mixture I) (y : I → ℚ) : Prog I R (Finset I) :=
  roundMix l (refineMix y l L)

variable {E : Env I R} (ht : ∀ U, E.test U = true ↔ P U) (hl : Full l)
include ht hl

theorem round_down (w : Rate) {f : Finset I → ℝ} (hf : Submodular f)
    (m : Combo P) (hy : ∀ e, 0 ≤ y e ∧ y e ≤ m.point.x e) :
    (rounding l m.items y).Safe E w
      ((m.items.length + l.length)*mergeCost w l.length) P ∧
    draw l (fun e => y e) f ≤ (rounding l m.items y).mean E f := by
  obtain ⟨hv,htot,hlen,he⟩ := refine_spec M l m.ok hy
  have hvec : vector (refineMix y l m.items) = fun e => (y e:ℝ) := by
    funext e
    rw [vector,he,if_pos (hl.2 e)]
  refine ⟨(round_safe M ht hl w hv).mono
    (Nat.mul_le_mul_right _ ((Nat.sub_le _ _).trans hlen)) (fun _ => id),?_⟩
  rw [← hvec]
  exact round_mean M ht hl hf hv (htot.trans m.unit)

lemma bounded {f : Finset I → ℝ} (hf : Submodular f)
    {V : ℝ} (ho : ∀ U, P U → f U ≤ V) (m : Combo P) :
    m.point.Bounded l f V := by
  intro y hy
  obtain ⟨hs,hm⟩ := round_down M ht hl ⟨0,0,0⟩ hf m hy
  exact hm.trans ((hs.mean_mono (f := f) (g := fun _ => V) ho).trans_eq
    (Prog.mean_const _ _ _))

end Tight.Packing
#print axioms Tight.Packing.round_down
#print axioms Tight.Packing.bounded
