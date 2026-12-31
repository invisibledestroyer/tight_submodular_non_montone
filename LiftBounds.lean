import LiftRepair

import Mathlib.Analysis.Calculus.TangentCone.Real

noncomputable section
namespace Tight.Repair
set_option linter.unusedSectionVars false
open Hardness Certificate Set
open scoped ContDiff
variable {I : Type} [Fintype I] [DecidableEq I]
variable {f g : E I → ℝ} {a b : ℝ} {n : ℕ}

abbrev cube (I : Type) := Icc (0 : E I) 1

lemma dadd (hf : Smooth f) (hg : Smooth g) (v : E I) :
    D v (fun x => f x + g x) = fun x => D v f x + D v g x := by
  funext x
  unfold D
  rw [fderiv_fun_add (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)]
  rfl

lemma dsub (hf : Smooth f) (hg : Smooth g) (v : E I) :
    D v (fun x => f x - g x) = fun x => D v f x - D v g x := by
  funext x
  unfold D
  rw [fderiv_fun_sub (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)]
  rfl

lemma dmul (hf : Smooth f) (hg : Smooth g) (v : E I) :
    D v (fun x => f x * g x) = fun x => D v f x * g x + f x * D v g x := by
  funext x
  unfold D
  rw [fderiv_fun_mul (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)]
  simp [mul_comm, add_comm]

lemma dconst (a : ℝ) (v : E I) : D v (fun _ => a) = fun _ => 0 := by
  funext; simp [D]

lemma dscale (hf : Smooth f) (a : ℝ) (v : E I) :
    D v (fun x => a * f x) = fun x => a * D v f x := by
  rw [dmul contDiff_const hf, dconst]
  simp

lemma dcomp (hf : Smooth f) (L : E I →L[ℝ] E I) (v : E I) :
    D v (fun x => f (L x)) = fun x => D (L v) f (L x) := by
  funext x
  exact DFunLike.congr_fun (fderiv_comp x (hf.differentiable (by simp) (L x))
    (L.differentiable x)) v |>.trans (by rw [L.fderiv]; rfl)

lemma dd (hf : Smooth f) (u v x : E I) :
    D u (D v f) x = fderiv ℝ (fderiv ℝ f) x u v := by
  unfold D
  rw [fderiv_clm_apply ((hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x)
    (differentiableAt_const _)]
  simp



def Bound : ℕ → ℝ → (E I → ℝ) → Prop
  | 0, a, f => ∀ x ∈ cube I, |f x| ≤ a
  | n+1, a, f => (∀ x ∈ cube I, |f x| ≤ a) ∧ ∀ i : A I, Bound n a (D (axis i) f)

lemma Bound.val (h : Bound n a f) : ∀ x ∈ cube I, |f x| ≤ a := by
  cases n with
  | zero => exact h
  | succ n => exact h.1

lemma Bound.weaken (h : Bound (n+1) a f) : Bound n a f := by
  induction n generalizing f with
  | zero => exact h.val
  | succ n ih => exact ⟨h.val, fun i => ih (h.2 i)⟩

lemma Bound.mono (h : Bound n a f) (hab : a ≤ b) : Bound n b f := by
  have h0 := fun x hx => (h.val x hx).trans hab
  induction n generalizing f with
  | zero => exact h0
  | succ n ih => exact ⟨h0, fun i => ih (h.2 i) (fun x hx => ((h.2 i).val x hx).trans hab)⟩

lemma Bound.add (h : Bound n a f) (k : Bound n b g) (hf : Smooth f) (hg : Smooth g) :
    Bound n (a+b) (fun x => f x + g x) := by
  induction n generalizing f g with
  | zero => exact fun x hx => (abs_add_le _ _).trans (add_le_add (h.val x hx) (k.val x hx))
  | succ n ih =>
    refine ⟨fun x hx => (abs_add_le _ _).trans (add_le_add (h.val x hx) (k.val x hx)), ?_⟩
    intro i
    rw [dadd hf hg]
    exact ih (h.2 i) (k.2 i) (smD hf _) (smD hg _)

lemma Bound.sub (h : Bound n a f) (k : Bound n b g) (hf : Smooth f) (hg : Smooth g) :
    Bound n (a+b) (fun x => f x - g x) := by
  induction n generalizing f g with
  | zero => exact fun x hx => (abs_sub _ _).trans (add_le_add (h.val x hx) (k.val x hx))
  | succ n ih =>
    refine ⟨fun x hx => (abs_sub _ _).trans (add_le_add (h.val x hx) (k.val x hx)), ?_⟩
    intro i
    rw [dsub hf hg]
    exact ih (h.2 i) (k.2 i) (smD hf _) (smD hg _)

lemma Bound.scale (h : Bound n a f) (hf : Smooth f) {c : ℝ} (hc : |c| ≤ 1) :
    Bound n a (fun x => c * f x) := by
  induction n generalizing f with
  | zero =>
    intro x hx
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hc).trans (h.val x hx)
  | succ n ih =>
    constructor
    · intro x hx
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) hc).trans (h.val x hx)
    intro i
    rw [dscale hf]
    exact ih (h.2 i) (smD hf _)


def Good (q : I → ℚ) : Prop := ∀ i, 0 < (q i : ℝ) ∧ (q i : ℝ) < 1
variable {q : I → ℚ}

lemma Good.abs (hq : Good q) (i : I) : |(q i : ℝ)| ≤ 1 ∧ |1 - (q i : ℝ)| ≤ 1 := by
  obtain ⟨h,k⟩ := hq i
  constructor <;> rw [abs_le] <;> constructor <;> linarith

lemma proj_mem (hq : Good q) {x : E I} (hx : x ∈ cube I) : proj q x ∈ cube I := by
  have ha (i : I) : 0 ≤ avg q x i ∧ avg q x i ≤ 1 := by
    have h := (hq i).1.le
    have k := sub_nonneg.mpr (hq i).2.le
    unfold avg
    refine ⟨add_nonneg (mul_nonneg h (hx.1.1 i)) (mul_nonneg k (hx.1.2 i)), ?_⟩
    linarith only [mul_le_of_le_one_right h (show x.1 i ≤ 1 from hx.2.1 i),
      mul_le_of_le_one_right k (show x.2 i ≤ 1 from hx.2.2 i)]
  exact ⟨⟨fun i => (ha i).1,fun i => (ha i).1⟩,
    ⟨fun i => (ha i).2,fun i => (ha i).2⟩⟩

lemma Bound.transverse (h : Bound (n+1) a f) (hf : Smooth f) (hq : Good q) (i : I) :
    Bound n (a+a) (D (normal q i) f) := by
  have he : D (normal q i) f = fun x =>
      (1 - (q i : ℝ)) * D (axis (.inl i)) f x - (q i : ℝ) * D (axis (.inr i)) f x := by
    funext x; simp [D, normal]
  rw [he]
  exact ((h.2 _).scale (smD hf _) (hq.abs i).2).sub
    ((h.2 _).scale (smD hf _) (hq.abs i).1)
    (contDiff_const.mul (smD hf _)) (contDiff_const.mul (smD hf _))

def idx : A I → I := Sum.elim id id
def wt (q : I → ℚ) : A I → ℝ := Sum.elim (fun i => (q i : ℝ)) (fun i => 1 - (q i : ℝ))

lemma proj_axis (q : I → ℚ) (i : A I) :
    proj q (axis i) = wt q i • (axis (.inl (idx i)) + axis (.inr (idx i))) := by
  change (avg q (axis i), avg q (axis i)) = _
  cases i <;> ext <;> simp [avg, axis, idx, wt] <;> split <;> simp_all

lemma Bound.project (h : Bound n a f) (hf : Smooth f) (ha : 0 ≤ a) (hq : Good q) :
    Bound n (2^n*a) (fun x => f (proj q x)) := by
  induction n generalizing f a with
  | zero =>
    rw [pow_zero,one_mul]
    exact fun _ hx => h.val _ (proj_mem hq hx)
  | succ n ih =>
    constructor
    · intro x hx
      exact (h.val _ (proj_mem hq hx)).trans
        (le_mul_of_one_le_left ha (one_le_pow₀ (by norm_num)))
    intro i
    rw [dcomp hf]
    have he : D (proj q (axis i)) f = fun x => wt q i *
        (D (axis (.inl (idx i))) f x + D (axis (.inr (idx i))) f x) := by
      funext x; simp [D, proj_axis, mul_add]
    have hw : |wt q i| ≤ 1 := by
      cases i with
      | inl j => exact (hq.abs j).1
      | inr j => exact (hq.abs j).2
    have hs := smD hf (axis (.inl (idx i)))
    have ht := smD hf (axis (.inr (idx i)))
    have hb : Bound n (a+a) (D (proj q (axis i)) f) := by
      rw [he]
      exact ((h.2 _).add (h.2 _) hs ht).scale (hs.add ht) hw
    rw [show (2:ℝ)^(n+1)*a = 2^n*(a+a) by ring]
    exact ih hb (smD hf _) (add_nonneg ha ha)

lemma smGap (i : I) : Smooth (gap i) :=
  poly_smooth ((RatPoly.left i).sub (RatPoly.right i))

lemma dgap (i : I) (v : E I) : D v (gap i) = fun _ => gap i v := by
  funext x
  have h := along (smGap i) x v 0
  rw [zero_smul, add_zero] at h
  apply h.unique
  simpa [gap] using (((hasDerivAt_id' (0:ℝ)).mul_const (v.1 i)).const_add (x.1 i)).sub
    (((hasDerivAt_id' (0:ℝ)).mul_const (v.2 i)).const_add (x.2 i))

lemma Bound.gap_mul (h : Bound n a f) (hf : Smooth f) (ha : 0 ≤ a) (i : I) :
    Bound n (((n:ℝ)+1)*a) (fun x => gap i x * f x) := by
  have hv (m : ℕ) (g : E I → ℝ) (k : Bound m a g) (x : E I) (hx : x ∈ cube I) :
      |gap i x * g x| ≤ ((m:ℝ)+1)*a := by
    have hg : |gap i x| ≤ 1 := by
      have ha : 0 ≤ x.1 i := hx.1.1 i
      have hb : x.1 i ≤ 1 := hx.2.1 i
      have hc : 0 ≤ x.2 i := hx.1.2 i
      have hd : x.2 i ≤ 1 := hx.2.2 i
      rw [gap,abs_le]; constructor <;> linarith
    rw [abs_mul]
    exact (mul_le_mul hg (k.val _ hx) (abs_nonneg _) zero_le_one).trans
      (mul_le_mul_of_nonneg_right (by simp) ha)
  induction n generalizing f with
  | zero => exact hv 0 f h
  | succ n ih =>
    refine ⟨hv _ _ h, ?_⟩
    intro j
    rw [dmul (smGap i) hf, dgap]
    have hg : |gap i (axis j)| ≤ 1 := by
      cases j <;> simp [gap, axis] <;> split <;> norm_num
    exact ((h.weaken.scale hf hg).add (ih (h.2 j) (smD hf _))
      (contDiff_const.mul hf) ((smGap i).mul (smD hf _))).mono (by push_cast; linarith)

lemma Bound.sum {ι : Type} (s : Finset ι) (F : ι → E I → ℝ)
    (hs : ∀ i, Smooth (F i)) (h : ∀ i, Bound n a (F i)) :
    Bound n (s.card*a) (fun x => ∑ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.card_empty, Nat.cast_zero,zero_mul,Finset.sum_empty]
    clear h
    induction n with
    | zero => exact fun _ _ => by simp
    | succ n ih => exact ⟨fun _ _ => by simp, fun i => by rw [dconst]; exact ih⟩
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi,Finset.card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
    exact ((h i).add ih (hs i) (ContDiff.sum (fun j _ => hs j))).mono (by linarith)

lemma smTerm (hf : Smooth f) (q : I → ℚ) (i : I) : Smooth (fixTerm q f i) :=
  (smGap i).mul ((smD hf _).comp (proj q).contDiff)

lemma smR (hf : Smooth f) (q : I → ℚ) : Smooth (R q f) :=
  hf.sub (ContDiff.sum (fun i _ => smTerm hf q i))

def loss (I : Type) [Fintype I] : ℝ := 1 + 24 * Fintype.card I

theorem Bound.repair (h : Bound 3 a f) (hf : Smooth f) (ha : 0 ≤ a) (hq : Good q) :
    Bound 2 (loss I * a) (R q f) := by
  have ht (i : I) : Bound 2 (24*a) (fixTerm q f i) := by
    have hh := (h.transverse hf hq i).project (smD hf _) (add_nonneg ha ha) hq
    exact (hh.gap_mul ((smD hf _).comp (proj q).contDiff) (by positivity) i).mono
      (by norm_num; linarith)
  have hs := Bound.sum Finset.univ _ (smTerm hf q) ht
  exact (h.weaken.sub hs hf (ContDiff.sum (fun i _ => smTerm hf q i))).mono
    (by simp only [loss, Finset.card_univ]; linarith)
#print axioms Bound.repair
end Tight.Repair
