import LiftPrimitive
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue

noncomputable section
namespace Tight.Repair
set_option linter.unusedSectionVars false
open Certificate Set
open scoped ContDiff
variable {I : Type} [Fintype I] [DecidableEq I]
variable {f g : E I → ℝ} {i : A I} {l : List (A I)}

lemma dcomm (hf : Smooth f) (u v : E I) : D u (D v f) = D v (D u f) := by
  funext x
  rw [dd hf, dd hf]
  exact (hf.contDiffAt (x := x)).isSymmSndFDerivAt (by simp; exact WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)) u v

def jet : List (A I) → (E I → ℝ) → E I → ℝ
  | [], f => f
  | i :: l, f => jet l (D (axis i) f)

lemma smJet (hf : Smooth f) (l : List (A I)) : Smooth (jet l f) := by
  induction l generalizing f with
  | nil => exact hf
  | cons i l ih => exact ih (smD hf _)

lemma djet (hf : Smooth f) (l : List (A I)) (i : A I) :
    D (axis i) (jet l f) = jet l (D (axis i) f) := by
  induction l generalizing f with
  | nil => rfl
  | cons j l ih => rw [jet,jet,ih (smD hf _),dcomm hf]

scoped instance axisBEq : BEq (A I) := ⟨fun x y => decide (x = y)⟩
scoped instance axisLawful : LawfulBEq (A I) where
  eq_of_beq := by intro x y h; exact of_decide_eq_true h
  rfl := by intro x; exact decide_eq_true rfl

lemma jet_erase (hf : Smooth f) (hi : i ∈ l) :
    jet l f = jet (l.erase i) (D (axis i) f) := by
  induction l generalizing f with
  | nil => simp at hi
  | cons j l ih =>
    by_cases e : j = i
    · subst j; rw [List.erase_cons_head, jet]
    · have hl := (List.mem_cons.mp hi).resolve_left (Ne.symm e)
      rw [List.erase_cons_tail (fun he => e (eq_of_beq he)),jet,jet,ih (smD hf _) hl,dcomm hf]

lemma jet_face (hf : Smooth f) (hi : i ∉ l) :
    jet l (fun x => f (face i x)) = fun x => jet l f (face i x) := by
  induction l generalizing f with
  | nil => rfl
  | cons j l ih =>
    simp only [List.mem_cons,not_or] at hi
    rw [jet,jet,dcomp hf,face_axis, if_neg hi.1,ih (smD hf _) hi.2]

lemma jet_agree (hf : Smooth f) (hg : Smooth g) (hi : i ∉ l)
    (he : ∀ x, f (face i x) = g (face i x)) (x : E I) :
    jet l f (face i x) = jet l g (face i x) := by
  have h := congrArg (jet l) (funext he)
  rw [jet_face hf hi,jet_face hg hi] at h
  exact congrFun h x

lemma mem_iff (x : E I) : x ∈ cube I ↔ ∀ j : A I, coord j x ∈ Icc (0 : ℝ) 1 := by
  constructor
  · intro hx j
    cases j with
    | inl j => exact ⟨hx.1.1 _, hx.2.1 _⟩
    | inr j => exact ⟨hx.1.2 _, hx.2.2 _⟩
  · intro h
    exact ⟨⟨fun j => (h (.inl j)).1,fun j => (h (.inr j)).1⟩,
      ⟨fun j => (h (.inl j)).2,fun j => (h (.inr j)).2⟩⟩

lemma segment_mem (i : A I) {x : E I} (hx : x ∈ cube I) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    face i x + t • axis i ∈ cube I := by
  rw [mem_iff]
  intro j
  by_cases h : j = i
  · simpa [face_eq,cadd,csub,csmul,caxis,h] using ht
  · simpa [face_eq,cadd,csub,csmul,caxis,h] using (mem_iff x).mp hx j

lemma face_mem (i : A I) {x : E I} (hx : x ∈ cube I) : face i x ∈ cube I := by
  simpa using segment_mem i hx (left_mem_Icc.mpr zero_le_one)

lemma propagate (hf : Smooth f) (hg : Smooth g) (i : A I) {δ : ℝ} (hδ : 0 < δ)
    (hd : ∀ y ∈ cube I, |D (axis i) f y - D (axis i) g y| ≤ δ)
    {x : E I} (hx : x ∈ cube I) (h₀ : |f (face i x) - g (face i x)| ≤ δ) :
    |f x - g x| ≤ δ + δ := by
  let H := fun y => f y - g y
  have ht := (mem_iff x).mp hx i
  have hk := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := fun t : ℝ => H (face i x + t • axis i))
    (f' := fun t => D (axis i) H (face i x + t • axis i))
    (a := 0) (b := 1) (C := δ)
    (fun t _ => (along (hf.sub hg) _ _ t).hasDerivWithinAt)
    (fun t h => by
      unfold H; rw [Real.norm_eq_abs,dsub hf hg]
      exact hd _ (segment_mem i hx (Ico_subset_Icc_self h))) _ ht
  simp only [show face i x + coord i x • axis i = x by rw [face_eq,sub_add_cancel],
    zero_smul,add_zero,sub_zero,Real.norm_eq_abs] at hk
  have hl := hk.trans (mul_le_of_le_one_right hδ.le ht.2)
  have ha := abs_sub_le (H x) (H (face i x)) 0
  rw [sub_zero,sub_zero] at ha
  exact ha.trans (add_le_add hl h₀)

#print axioms jet_erase
#print axioms propagate
end Tight.Repair
