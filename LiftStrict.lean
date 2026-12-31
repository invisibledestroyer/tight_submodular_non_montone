import LiftBounds

noncomputable section
namespace Tight.Repair
set_option linter.unusedSectionVars false
open Certificate Hardness Set
open scoped ContDiff
variable {I : Type} [Fintype I] [DecidableEq I]
variable {q : I → ℚ} {f g : E I → ℝ} {a : ℝ} {n : ℕ}

lemma cube_diff : UniqueDiffOn ℝ (cube I) := by
  unfold cube
  rw [Icc_prod_eq]
  have hc : Convex ℝ (Icc (0 : I → ℝ) 1) := by
    rw [← pi_univ_Icc]; exact convex_pi (fun _ _ => convex_Icc _ _)
  apply uniqueDiffOn_convex (hc.prod hc)
  let w : I → ℝ := fun _ => 1/2
  have h : w ∈ interior (Icc (0 : I → ℝ) 1) := by
    apply mem_interior_iff_mem_nhds.mpr
    exact pi_Icc_mem_nhds (by intro i; change (0:ℝ) < 1/2; norm_num)
      (by intro i; change (1:ℝ)/2 < 1; norm_num)
  rw [interior_prod_eq]
  exact ⟨(w,w), h,h⟩

lemma Bound.congr (h : Bound n a f) (hf : Smooth f) (hg : Smooth g) (he : EqOn f g (cube I)) :
    Bound n a g := by
  induction n generalizing f g with
  | zero => exact fun x hx => (he hx) ▸ h.val x hx
  | succ n ih =>
    constructor
    · intro x hx; rw [← he hx]; exact h.val x hx
    intro i
    apply ih (h.2 i) (smD hf _) (smD hg _)
    intro x hx
    have hu := cube_diff x hx
    unfold D
    rw [← (hf.differentiable (by simp) x).fderivWithin hu,
        ← (hg.differentiable (by simp) x).fderivWithin hu,
        fderivWithin_congr' he hx]

def Bal (q : I → ℚ) (f : E I → ℝ) : Prop :=
  ∀ i w, w ∈ Icc (0 : I → ℝ) 1 → D (normal q i) f (w,w) = 0

theorem repair_error (hf : Smooth f) (hg : Smooth g) (hq : Good q) (hb : Bal q f)
    (ha : 0 ≤ a) (h : Bound 3 a (fun x => g x - f x)) :
    Bound 2 (loss I * a) (fun x => R q g x - f x) := by
  apply (h.repair (hg.sub hf) ha hq).congr (smR (hg.sub hf) q) ((smR hg q).sub hf)
  intro x hx
  have hp := proj_mem hq hx
  have hw : avg q x ∈ Icc (0 : I → ℝ) 1 := ⟨hp.1.1,hp.2.1⟩
  have hz (i : I) : D (normal q i) f (proj q x) = 0 := hb i _ hw
  simp only [R,fixTerm,dsub hg hf,hz,sub_zero]
  ring

def mass (q : I → ℚ) (x : E I) := ∑ i, avg q x i
def topVal (I : Type) [Fintype I] : ℝ := 1 + (Fintype.card I : ℝ)^2
def pad (q : I → ℚ) (x : E I) := topVal I - mass q x * mass q x

lemma rat_mass (q : I → ℚ) : RatPoly (mass q) := by
  apply poly_sum _ (fun i x => avg q x i)
  intro i
  simpa [avg] using ((RatPoly.rational (q i)).mul (RatPoly.left i)).add
    (((RatPoly.rational 1).sub (RatPoly.rational (q i))).mul (RatPoly.right i))

lemma rat_pad (q : I → ℚ) : RatPoly (pad q) := by
  have ht : RatPoly (I := I) (fun _ => topVal I) := by
    have h : topVal I = ((1 + (Fintype.card I : ℚ)^2 : ℚ) : ℝ) := by
      unfold topVal
      norm_cast
    rw [h]
    exact RatPoly.rational _
  exact ht.sub ((rat_mass q).mul (rat_mass q))

lemma pad_bounds (hq : Good q) {x : E I} (hx : x ∈ cube I) :
    1 ≤ pad q x ∧ pad q x ≤ topVal I := by
  have hp := proj_mem hq hx
  have hm : 0 ≤ mass q x := Finset.sum_nonneg fun i _ => hp.1.1 i
  have ht : mass q x ≤ Fintype.card I := by
    simpa [mass] using Finset.sum_le_sum (s := Finset.univ)
      (fun i _ => (show avg q x i ≤ 1 from hp.2.1 i))
  unfold pad topVal
  constructor
  · nlinarith only [mul_self_le_mul_self hm ht]
  · exact sub_le_self _ (mul_self_nonneg _)

lemma dmass (q : I → ℚ) (v : E I) : D v (mass q) = fun _ => mass q v := by
  funext x
  have he (s : ℝ) : mass q (x + s • v) = mass q x + s * mass q v := by
    simp only [mass, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp [avg]; ring
  have h := along (poly_smooth (rat_mass q)) x v 0
  simp only [he, zero_smul, add_zero] at h
  exact h.unique (by simpa using ((hasDerivAt_id' (0:ℝ)).mul_const (mass q v)).const_add (mass q x))

lemma mass_axis (q : I → ℚ) (i : A I) : mass q (axis i) = wt q i := by
  cases i <;> simp [mass,avg,axis,wt]

lemma dpad (q : I → ℚ) (v : E I) :
    D v (pad q) = fun x => (-2 * mass q v) * mass q x := by
  have hm := poly_smooth (rat_mass q)
  unfold pad
  rw [dsub contDiff_const (hm.mul hm), dconst, dmul hm hm, dmass]
  funext; ring

lemma pad_bal (q : I → ℚ) : Bal q (pad q) := by
  intro i w _
  have he : avg q (normal q i) = 0 := congrArg Prod.fst (proj_normal q i)
  rw [dpad]
  simp [mass,he]

lemma pad_hess (q : I → ℚ) (i j : A I) (x : E I) :
    D (axis j) (D (axis i) (pad q)) x = -2 * wt q i * wt q j := by
  rw [dpad,dscale (poly_smooth (rat_mass q)),dmass,mass_axis,mass_axis]

lemma wt_pos (hq : Good q) (i : A I) : 0 < wt q i := by
  cases i with
  | inl j => exact (hq j).1
  | inr j => exact sub_pos.mpr (hq j).2

lemma margin [Nonempty I] (hq : Good q) {ε : ℝ} (he : 0 < ε) :
    ∃ t : ℚ, 0 < (t : ℝ) ∧ (t : ℝ) * topVal I ≤ ε/2 ∧
      ∃ a : ℝ, 0 < a ∧ loss I * a ≤ ε/2 ∧ loss I * a < (t : ℝ) ∧
        ∀ i j, loss I * a < (t : ℝ) * (2 * wt q i * wt q j) := by
  have ht : 0 < topVal I := by unfold topVal; positivity
  obtain ⟨t,ht₁,ht₂⟩ := exists_rat_btwn (div_pos (half_pos he) ht)
  obtain ⟨k,_,hk⟩ := Finset.univ.exists_min_image (wt q) Finset.univ_nonempty
  have hl : 0 < loss I := by unfold loss; positivity
  have hw := wt_pos hq k
  let m := min (ε/2) (min (t:ℝ) ((t:ℝ)*(2*wt q k*wt q k)))
  have hm : 0 < m := lt_min (half_pos he) (lt_min ht₁ (by positivity))
  refine ⟨t, ht₁, ((lt_div_iff₀ ht).mp ht₂).le, m/2/loss I,
    div_pos (half_pos hm) hl, ?_⟩
  rw [mul_div_cancel₀ _ hl.ne']
  have hs := half_lt_self hm
  unfold m at hs
  rw [lt_min_iff,lt_min_iff] at hs
  refine ⟨hs.1.le,hs.2.1,fun i j => hs.2.2.trans_le ?_⟩
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (mul_le_mul_of_nonneg_left (hk i (Finset.mem_univ _)) (by norm_num))
      (hk j (Finset.mem_univ _)) hw.le (by have := wt_pos hq i; positivity)) ht₁.le

#print axioms repair_error
#print axioms margin
end Tight.Repair
