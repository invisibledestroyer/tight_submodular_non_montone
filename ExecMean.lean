import ExecProgram
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace Tight.Exec.Prog
variable {I R α β : Type} {E : Env I R} {w : Rate} {t : Prog I R α} {b : ℕ}
    {Q : α → Prop}

lemma Safe.mean_mono (h : t.Safe E w b Q) {f g : α → ℝ} (hfg : ∀ a, Q a → f a ≤ g a) :
    t.mean E f ≤ t.mean E g := by
  induction t generalizing b with
  | done a => exact hfg a h
  | check U k ih =>
    rw [Safe] at h
    rw [mean,mean]
    exact ih _ h.2
  | read U k ih =>
    rw [Safe] at h
    rw [mean,mean]
    exact ih _ h.2
  | toss p k ih =>
    rw [Safe] at h
    rw [mean,mean]
    exact add_le_add (mul_le_mul_of_nonneg_left (ih _ (h.2.2.2 true))
      (by exact_mod_cast h.1)) (mul_le_mul_of_nonneg_left (ih _ (h.2.2.2 false))
      (sub_nonneg.mpr (by exact_mod_cast h.2.1)))

lemma mean_const (t : Prog I R α) (E : Env I R) (v : ℝ) : t.mean E (fun _ => v) = v := by
  induction t <;> simp_all only [mean] <;> ring

lemma Safe.mean_eq (h : t.Safe E w b Q) {f : α → ℝ} {v : ℝ} (he : ∀ a, Q a → f a = v) :
    t.mean E f = v := by
  have h₁ := h.mean_mono (f := f) (g := fun _ => v) (fun a ha => (he a ha).le)
  have h₂ := h.mean_mono (g := f) (f := fun _ => v) (fun a ha => (he a ha).ge)
  exact (le_antisymm h₁ h₂).trans (mean_const _ _ _)

lemma Safe.fixed {a : α} (h : t.Safe E w b (· = a)) (g : α → Prog I R β) (f : β → ℝ) :
    (t.bind g).mean E f = (g a).mean E f := by
  rw [mean_bind]
  exact h.mean_eq (by rintro x rfl; rfl)

end Tight.Exec.Prog
#print axioms Tight.Exec.Prog.Safe.fixed
