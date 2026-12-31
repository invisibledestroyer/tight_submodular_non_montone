import FairFloor
import FairFloorDen

/-! A universal finite denominator bound for a symmetric real layer.
The common denominator grows linearly with the support size for fixed δ.
The full space of weight vectors on this grid can still be exponential. -/
namespace Tight.Fair
open Finset Sampling Compare DetRound
variable {Ω I B : Type} [Fintype Ω] [Fintype I] [DecidableEq I]
    {l : List I} {p : Ω → ℝ} {Z : Ω → Finset I} {δ : ℝ}

def gridMass (D : ℕ) (c : Ω → Fin (D+1)) (o : Ω) : ℚ := ((c o).val:ℚ)/D

lemma grid_of_den {D : ℕ} (hD : 0 < D) {u : ℚ} (h₀ : 0 ≤ u) (h₁ : u ≤ 1)
    (hd : u.den ∣ D) : ∃ c : Fin (D+1), (c.val:ℚ)/D = u := by
  rcases h₀.eq_or_lt with h|h
  · exact ⟨0,by simp [← h]⟩
  rcases h₁.eq_or_lt with h'|h'
  · exact ⟨Fin.last D,by simp [h',hD.ne']⟩
  obtain ⟨k,_,hk,he⟩ := Certificate.count_of_ratio u h h' hD hd
  refine ⟨⟨k,Nat.lt_succ_of_lt hk⟩,Rat.cast_injective (α := ℝ) ?_⟩
  simpa only [Rat.cast_div,Rat.cast_natCast] using he

omit [Fintype I] in
lemma Layer.grid {q : Ω → ℚ} {D : ℕ} (h : Layer l δ q Z) (hD : 0 < D)
    (hd : ∀ o, (q o).den ∣ D) : ∃ c : Ω → Fin (D+1), gridMass D c = q := by
  have hu (o : Ω) : q o ≤ 1 := (single_le_sum (f := q)
    (fun o _ => h.nn o) (mem_univ o)).trans_eq h.total
  choose c hc using fun o => grid_of_den hD (h.nn o) (hu o) (hd o)
  exact ⟨c,funext hc⟩

variable (hl : Full l) (hd : 0 < δ) (hd' : δ < 1)
    (hp : ∀ w, 0 ≤ p w) (ht : ∑ w, p w = 1) (e : Ω ≃ Ω)
    (he : ∀ w, p (e w) = p w) (hz : ∀ w, Z (e w) = (Z w)ᶜ)
    (ha : Associated p Z)
    (hlow : ∀ f : Finset I → ℝ, Submodular f → (∀ U, 0 ≤ f U) →
      (1-δ/2)*draw l (fun _ => 1/2) f ≤ ∑ w, p w * f (Z w))

include hl hd hd' hp ht he hz ha hlow

theorem rational_layer_finite :
    ∃ q : Ω → ℚ, Layer l δ (robustMass q) (robustSet Z) ∧
      (∀ o, (q o).den ∣ floorDen (δ/4) (Fintype.card Ω)) ∧
      (∀ w, (robustMass q w).den ∣ robustDen δ (Fintype.card Ω)) := by
  let D := floorDen (δ/4) (Fintype.card Ω)
  let q := fun o => floorGrid D ((1-δ/4)*p o)
  have hD : 0 < D := floorDen_pos _ _
  have hb : 0 < δ/4 := by positivity
  have hb' : δ/4 < 1 := by linarith only [hd']
  have hq (o : Ω) : 0 ≤ q o := floorGrid_nn _ _
  have hu (o : Ω) : (q o:ℝ) ≤ (1-δ/4)*p o :=
    floorGrid_le hD (mul_nonneg (sub_nonneg.mpr hb'.le) (hp o))
  have hr : (∑ o, ((1-δ/4)*p o - (q o:ℝ))) ≤ (δ/4)^2/16 :=
    (floorGrid_sum hD (fun o => (1-δ/4)*p o)).trans (floorDen_error hb _)
  have hsum : ∑ o, q o ≤ 1 := by exact_mod_cast robust_subprob ht hb.le hu
  have hden (o : Ω) : (q o).den ∣ D := floorGrid_den _ _
  refine ⟨q,?_,hden,robustMass_den hden⟩
  exact ⟨robustMass_nn hq hsum,robustMass_total q,
    robust_half e (fun o => by simp only [q,he]) hz,
    robust_assoc hp ht ha hb hb' hq hu hr,
    fun f hf hn => robust_lower hl hd hd' ht hu hr hf hn (hlow f hf hn)⟩

theorem rational_layer_packed [Fintype B] (g : Ω ⊕ Bool → B) (Y : B → Finset I)
    (hg : ∀ w, Y (g w) = robustSet Z w) :
    let D := robustDen δ (Fintype.card Ω)
    ∃ c : B → Fin (D+1), Layer l δ (gridMass D c) Y := by
  obtain ⟨q,h,_,hden⟩ := rational_layer_finite hl hd hd' hp ht e he hz ha hlow
  have hc := h.compress g Y hg
  obtain ⟨c,heq⟩ := hc.grid (robustDen_pos _ _) (packed_den hden g)
  exact ⟨c,heq.symm ▸ hc⟩

end Tight.Fair
#print axioms Tight.Fair.rational_layer_finite
#print axioms Tight.Fair.rational_layer_packed
