import ExecSelect
import ExecSum

namespace Tight.Exec
variable {I R : Type} (le : R → R → Bool)

def compete (t u : Prog I R (Finset I)) :=
  t.bind fun A => u.bind fun B => better le A B

variable {E : Env I R} {P : Finset I → Prop} {w : Rate} {b c : ℕ}
   {t u : Prog I R (Finset I)}

lemma compete_safe (ht : t.Safe E w b P) (hu : u.Safe E w c P) :
    (compete le t u).Safe E w (b+(c+(w.value+w.value))) P :=
  ht.bind fun _ ha => hu.bind fun _ hb => better_safe le w E ha hb

lemma compete_mean {f : Finset I → ℝ}
    (hc : ∀ A B, le (E.value A) (E.value B) = true ↔ f A ≤ f B)
    (ht : t.Safe E w b P) (hu : u.Safe E w c P) :
    t.mean E f ≤ (compete le t u).mean E f ∧ u.mean E f ≤ (compete le t u).mean E f := by
  simp only [compete,Prog.mean_bind,better_mean le hc]
  constructor
  · apply ht.mean_mono
    intro A _
    exact (Prog.mean_const u E (f A)).symm.le.trans (hu.mean_mono (fun B _ => le_max_left _ _))
  exact (Prog.mean_const t E (u.mean E f)).symm.le.trans (ht.mean_mono
    fun A _ => hu.mean_mono (fun B _ => le_max_right _ _))

namespace Prog
variable {α : Type} {F : Env I ℝ} {Q : α → Prop} {p : Prog I ℝ α}

lemma Safe.mean_affine_bound (h : p.Safe F w b Q)
    (f g : α → ℝ) (r s v : ℝ)
    (he : ∀ a, Q a → v ≤ r*f a + s*g a) :
    v ≤ r*p.mean F f + s*p.mean F g := by
  have hx := h.mean_mono (f := fun _ => v) (g := fun a => r*f a + s*g a) he
  rw [mean_const,mean_add F p (fun a => r*f a) (fun a => s*g a),mean_mul,mean_mul] at hx
  exact hx

end Prog
end Tight.Exec
#print axioms Tight.Exec.compete_mean
#print axioms Tight.Exec.Prog.Safe.mean_affine_bound
