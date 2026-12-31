import FairPush

/-! Encode each compressed atom with two equal-mass orientations. If
the original law was symmetric under complementation, this preserves
all expectations and makes the pairing a literal bit flip. -/
namespace Tight.Fair
open Finset
variable {Ω B I : Type} [Fintype Ω] [Fintype B] [Fintype I] [DecidableEq I]

noncomputable def pairMass (p : Ω → ℝ) (e : Ω → B) (v : B × Bool) : ℝ := by
  classical
  exact (∑ w, if e w = v.1 then p w else 0)/2

def pairSet (Y : B → Finset I) (v : B × Bool) :=
  if v.2 then Y v.1 else (Y v.1)ᶜ

def pairFlip : (B × Bool) ≃ (B × Bool) where
  toFun v := (v.1,!v.2)
  invFun v := (v.1,!v.2)
  left_inv _ := by simp
  right_inv _ := by simp

variable {p : Ω → ℝ} {Z : Ω → Finset I}

omit [Fintype B] in
lemma pair_nn (hp : ∀ w, 0 ≤ p w) (e : Ω → B) (v : B × Bool) :
    0 ≤ pairMass p e v := by
  unfold pairMass
  apply div_nonneg _ (by norm_num)
  exact sum_nonneg fun w _ => by split; exact hp w; exact le_rfl

omit [Fintype B] in
lemma pair_mass_flip (p : Ω → ℝ) (e : Ω → B) (v : B × Bool) :
    pairMass p e (pairFlip v) = pairMass p e v := rfl

omit [Fintype B] in
lemma pair_set_flip (Y : B → Finset I) (v : B × Bool) :
    pairSet Y (pairFlip v) = (pairSet Y v)ᶜ := by
  rcases v with ⟨b,_|_⟩ <;> simp [pairSet,pairFlip]

lemma pair_raw (p : Ω → ℝ) (e : Ω → B) (g : B × Bool → ℝ) :
    (∑ v, pairMass p e v * g v) =
      ((∑ w, p w * g (e w,true)) + ∑ w, p w * g (e w,false)) / 2 := by
  classical
  have h (t : Bool) : (∑ b, pairMass p e (b,t) * g (b,t)) =
      (∑ w, p w * g (e w,t))/2 := by
    simp only [pairMass,div_mul_eq_mul_div,← sum_div,sum_mul]
    rw [sum_comm]
    congr 1
    apply sum_congr rfl
    intro w _
    rw [sum_eq_single (e w)]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    simp
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,sum_add_distrib,h,add_div]

lemma pair_total (ht : ∑ w, p w = 1) (e : Ω → B) : ∑ v, pairMass p e v = 1 := by
  have h := pair_raw p e (fun _ => 1)
  norm_num [ht] at h
  exact h

theorem pair_eval (e : Ω → B) (Y : B → Finset I) (he : ∀ w, Y (e w) = Z w)
    (σ : Ω ≃ Ω) (hσ : ∀ w, p (σ w) = p w) (hc : ∀ w, Z (σ w) = (Z w)ᶜ)
    (f : Finset I → ℝ) :
    (∑ v, pairMass p e v * f (pairSet Y v)) = ∑ w, p w * f (Z w) := by
  have hh : (∑ w, p w * f (Z w)ᶜ) = ∑ w, p w * f (Z w) := by
    simpa only [hσ,hc] using σ.sum_comp (fun w => p w * f (Z w))
  rw [pair_raw p e (fun v => f (pairSet Y v))]
  simp only [pairSet,he,↓reduceIte,Bool.false_eq_true,hh]
  ring

end Tight.Fair
#print axioms Tight.Fair.pair_nn
#print axioms Tight.Fair.pair_total
#print axioms Tight.Fair.pair_mass_flip
#print axioms Tight.Fair.pair_set_flip
#print axioms Tight.Fair.pair_eval
