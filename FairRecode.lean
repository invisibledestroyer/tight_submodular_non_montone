import FairNoise
import FairIIDMap

/-! Any finite symmetric integer law is a Noise. The containing interval
may have empty sites and is independent of the stored support bound. -/
noncomputable section
namespace Tight.Fair
open Finset

theorem recode {Ω : Type} [Fintype Ω] {p : Ω → ℝ}
    (hp : ∀ w, 0 ≤ p w) (ht : ∑ w, p w = 1) (g : Ω → ℤ) (σ : Ω ≃ Ω)
    (hs : ∀ w, p (σ w) = p w) (hg : ∀ w, g (σ w) = -g w) :
    ∃ (a : Noise) (e : Ω → a.X), a.p = pushMass p e ∧ ∀ w, a.val (e w) = g w := by
  let D := ∑ w, (g w).natAbs
  have hb (w : Ω) : (g w).natAbs ≤ D :=
    single_le_sum (f := fun w => (g w).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ w)
  let e : Ω → Fin (2*D+1) := fun w =>
    ⟨(g w + D).toNat,by have := hb w; omega⟩
  have he (w : Ω) : ((e w).val:ℤ) - D = g w := by
    have := hb w
    simp only [e]
    omega
  have hr (w : Ω) : e (σ w) = (e w).rev := by
    apply Fin.ext
    have h₁ := he (σ w)
    have h₂ := he w
    rw [hg] at h₁
    rw [Fin.val_rev]
    omega
  have hflip (i : Fin (2*D+1)) : pushMass p e i.rev = pushMass p e i := by
    unfold pushMass
    rw [← σ.sum_comp (fun w => if e w = i.rev then p w else 0)]
    refine sum_congr rfl fun w _ => ?_
    rw [hs,hr]
    have hi : (e w).rev = i.rev ↔ e w = i :=
      ⟨fun h => by simpa using congrArg Fin.rev h,congrArg Fin.rev⟩
    simp only [hi]
  exact ⟨⟨D,pushMass p e,push_nn hp e,push_total ht e,hflip⟩,e,rfl,he⟩

end Tight.Fair
#print axioms Tight.Fair.recode
