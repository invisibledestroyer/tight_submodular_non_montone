import Hessian
import Limits

/-!
# Flattening on a band of positive width

Use the one-norm to state the quantitative estimates. Any choice of norm
in finite dimension only affects their constants. The input consists of
derivative bounds, transverse balance, and the cutoff's plateau values.
The proof derives both gap estimates on the segment from Πx to x, then
produces an actual flat certificate with the same score.
-/

noncomputable section
namespace Tight.Smoothing
open Set Hessian Hardness Blocks Submodular

private theorem upper_line {f d : ℝ → ℝ} {K : ℝ}
    (hf : f 0 = 0) (hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f (d t) t)
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, d t ≤ K) :
    ∀ t ∈ Icc (0 : ℝ) 1, f t ≤ K * t := by
  have hK (t : ℝ) : HasDerivAt (fun s => K * s) K t := by
    simpa using (hasDerivAt_id' t).const_mul K
  exact image_le_of_deriv_right_le_deriv_boundary
    (f := f) (f' := d) (a := 0) (b := 1) (B := fun t => K * t) (B' := fun _ => K)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (by simp [hf]) (fun t _ => (hK t).continuousAt.continuousWithinAt)
    (fun t _ => (hK t).hasDerivWithinAt)
    (fun t ht => hb t (Ico_subset_Icc_self ht))

private theorem abs_line {f d : ℝ → ℝ} {K : ℝ}
    (hf : f 0 = 0) (hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f (d t) t)
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, |d t| ≤ K) :
    ∀ t ∈ Icc (0 : ℝ) 1, |f t| ≤ K * t := by
  intro t ht
  refine abs_le.mpr ⟨?_, upper_line hf hd (fun s hs => (abs_le.mp (hb s hs)).2) t ht⟩
  exact neg_le.mp (upper_line (f := fun x => -f x) (d := fun x => -d x)
    (by simp [hf]) (fun s hs => (hd s hs).neg)
    (fun s hs => neg_le.mpr (abs_le.mp (hb s hs)).1) t ht)

variable {I S : Type} [Fintype S]

def project (H : I → Finset S) (x : Pair I) : Pair I :=
  let w := fun j => density (H j) * x.1 j + (1 - density (H j)) * x.2 j
  (w, w)

theorem project_line (H : I → Finset S) (x u : Pair I) (t : ℝ) :
    project H (x + t • u) = project H x + t • project H u := by
  ext j <;> simp [project] <;> ring

theorem project_residual (H : I → Finset S) (x : Pair I) :
    project H (x - project H x) = 0 := by
  ext j <;> simp [project] <;> ring

private theorem mix {q x y : ℝ} (hq : 0 ≤ q ∧ q ≤ 1) (hx : 0 ≤ x ∧ x ≤ 1)
    (hy : 0 ≤ y ∧ y ≤ 1) :
    0 ≤ q*x + (1-q)*y ∧ q*x + (1-q)*y ≤ 1 := by
  have h := sub_nonneg.mpr hq.2
  refine ⟨add_nonneg (mul_nonneg hq.1 hx.1) (mul_nonneg h hy.1), ?_⟩
  linarith only [mul_le_mul_of_nonneg_left hx.2 hq.1, mul_le_mul_of_nonneg_left hy.2 h]

private theorem box {u v : I → ℝ} (hu : ∀ i, 0 ≤ u i ∧ u i ≤ 1)
    (hv : ∀ i, 0 ≤ v i ∧ v i ≤ 1) : (u,v) ∈ Icc (0 : Pair I) 1 :=
  ⟨⟨fun j => (hu j).1, fun j => (hv j).1⟩, ⟨fun j => (hu j).2, fun j => (hv j).2⟩⟩

private theorem segment {x y : Pair I} (hx : x ∈ Icc (0 : Pair I) 1)
    (hy : y ∈ Icc (0 : Pair I) 1) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    y + t • (x-y) ∈ Icc (0 : Pair I) 1 := by
  have he : y + t • (x-y) = t • x + (1-t) • y := by
    rw [smul_sub, sub_smul, one_smul]
    abel
  rw [he]
  exact box (fun j => mix ht ⟨hx.1.1 j, hx.2.1 j⟩ ⟨hy.1.1 j, hy.2.1 j⟩)
    (fun j => mix ht ⟨hx.1.2 j, hx.2.2 j⟩ ⟨hy.1.2 j, hy.2.2 j⟩)

variable [AddGroup S]

theorem project_mem (H : I → Finset S) {x : Pair I} (hx : x ∈ Icc (0 : Pair I) 1) :
    project H x ∈ Icc (0 : Pair I) 1 := by
  have h (j : I) := mix (density_bounds (H j)) ⟨hx.1.1 j, hx.2.1 j⟩ ⟨hx.1.2 j, hx.2.2 j⟩
  exact box h h

def projectedAlong (H : I → Finset S) {J : Pair I → ℝ} (d : Along J) :
    Along (J ∘ project H) where
  first x u := d.first (project H x) (project H u)
  second x u v := d.second (project H x) (project H u) (project H v)
  deriv x u t ht := by
    have hm := project_mem H ht
    rw [project_line] at hm
    simp_rw [Function.comp_apply, project_line]
    exact d.deriv _ _ _ hm
  deriv_first x u v t ht := by
    have hm := project_mem H ht
    rw [project_line] at hm
    simp_rw [project_line]
    exact d.deriv_first _ _ _ _ hm

variable [Fintype I]

def size (u : Pair I) : ℝ := ∑ i, |coord u i|

theorem size_eq_mass {u : Pair I} (hu : 0 ≤ u) : size u = mass u :=
  Finset.sum_congr rfl fun i _ => abs_of_nonneg (coord_nonneg hu i)

def radius (H : I → Finset S) (x : Pair I) : ℝ := size (x - project H x)

omit [AddGroup S] in
theorem min_density {A : Finset S} (hA : A.Nonempty) :
    1 / (Fintype.card S : ℝ) ≤ density A := by
  exact div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_pos.mpr hA)
    (Nat.cast_nonneg _)

omit [Fintype I] in
theorem project_nonneg (H : I → Finset S) {u : Pair I} (hu : 0 ≤ u) : 0 ≤ project H u := by
  have h (j : I) := add_nonneg (mul_nonneg (density_bounds (H j)).1 (hu.1 j))
    (mul_nonneg (sub_nonneg.mpr (density_bounds (H j)).2) (hu.2 j))
  exact ⟨h,h⟩

variable [DecidableEq S]

theorem mass_project (H : I → Finset S) (hH : ∀ j, (H j).Nonempty)
    (hC : ∀ j, ((H j)ᶜ).Nonempty) {u : Pair I} (hu : 0 ≤ u) :
    1 / (Fintype.card S : ℝ) * mass u ≤ mass (project H u) := by
  have h (j : I) := min_density (hC j)
  simp_rw [density_compl] at h
  unfold mass
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  cases i with
  | inl j =>
    exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right (min_density (hH j)) (hu.1 j))
      (mul_nonneg (sub_nonneg.mpr (density_bounds (H j)).2) (hu.2 j))
  | inr j =>
    exact le_add_of_nonneg_of_le (mul_nonneg (density_bounds (H j)).1 (hu.1 j))
      (mul_le_mul_of_nonneg_right (h j) (hu.2 j))

/-- A bounded Hessian is stated in the induced bilinear norm. Balance is
the invariance of the first derivative at a diagonal point under projecting
its direction. The room inequality uses a conservative common curvature
margin for J and J ∘ Π. -/
structure Data (I S : Type) [Fintype I] [Fintype S] [AddGroup S] [DecidableEq S] where
  H : I → Finset S
  hH : ∀ j, (H j).Nonempty
  hC : ∀ j, ((H j)ᶜ).Nonempty
  J : Pair I → ℝ
  θ : Pair I → ℝ
  d : Along J
  dθ : Along θ
  U : ℝ
  diag : ℝ
  ζ : ℝ
  a : ℝ
  K : ℝ
  A : ℝ
  B : ℝ
  hζ : 0 < ζ
  ha : 0 ≤ a
  hK : 0 ≤ K
  hW : 0 < J (1,0)
  bounds : ∀ x ∈ Icc (0 : Pair I) 1, J x ∈ Icc (0 : ℝ) U
  maximum : ∀ w, (∀ j, 0 ≤ w j ∧ w j ≤ density (H j)) → J (w,w) ≤ diag
  balance : ∀ x ∈ Icc (0 : Pair I) 1, ∀ u,
    d.first (project H x) u = d.first (project H x) (project H u)
  bounded : ∀ x ∈ Icc (0 : Pair I) 1, ∀ u v,
    |d.second x u v| ≤ K * size u * size v
  curv : ∀ x ∈ Icc (0 : Pair I) 1, ∀ u v, 0 ≤ u → 0 ≤ v →
    d.second x u v ≤ -a * mass u * mass v
  range : ∀ x ∈ Icc (0 : Pair I) 1, θ x ∈ Icc (0 : ℝ) 1
  near : ∀ x ∈ Icc (0 : Pair I) 1, (∀ j, |x.1 j - x.2 j| < ζ) → θ x = 0
  far : θ (1,0) = 1
  firstCutoff : ∀ x ∈ Icc (0 : Pair I) 1, ∀ u, 0 ≤ u →
    |dθ.first x u| * radius H x ≤ A * mass u
  secondCutoff : ∀ x ∈ Icc (0 : Pair I) 1, ∀ u v, 0 ≤ u → 0 ≤ v →
    |dθ.second x u v| * radius H x ^ 2 ≤ B * mass u * mass v
  room : (2 * A + B) * K ≤ a * (1 / (Fintype.card S : ℝ)) ^ 2

namespace Data
variable (C : Data I S)

def score : ℝ := C.diag / C.J (1,0)

/-- Integrate the Hessian along just the displacement from Πx to x. -/
theorem first_line (x : Pair I) (hx : x ∈ Icc (0 : Pair I) 1) (u : Pair I) :
    ∀ t ∈ Icc (0 : ℝ) 1,
      |C.d.first (project C.H x + t • (x - project C.H x)) u -
        C.d.first (project C.H x) u| ≤ C.K * radius C.H x * size u * t := by
  apply abs_line (d := fun t => C.d.second (project C.H x + t • (x - project C.H x))
    (x - project C.H x) u)
  · simp
  · exact fun t ht => (C.d.deriv_first _ _ _ t
      (segment hx (project_mem C.H hx) ht)).sub_const _
  · exact fun t ht => C.bounded _ (segment hx (project_mem C.H hx) ht) _ _

theorem first_gap (x : Pair I) (hx : x ∈ Icc (0 : Pair I) 1)
    (u : Pair I) (hu : 0 ≤ u) :
    |C.d.first x u - (projectedAlong C.H C.d).first x u| ≤ C.K * mass u * radius C.H x := by
  have h := C.first_line x hx u 1 (right_mem_Icc.mpr zero_le_one)
  rw [one_smul, add_sub_cancel, mul_one, size_eq_mass hu, mul_right_comm, C.balance x hx u] at h
  exact h

theorem gap (x : Pair I) (hx : x ∈ Icc (0 : Pair I) 1) :
    |C.J x - C.J (project C.H x)| ≤ C.K * radius C.H x ^ 2 := by
  let y := project C.H x
  have hy := project_mem C.H hx
  have hz : C.d.first y (x-y) = 0 := by
    have h := C.d.deriv y 0 0 (by simpa [y] using hy)
    simp only [smul_zero, add_zero] at h
    rw [C.balance x hx, project_residual]
    exact h.unique (hasDerivAt_const _ _)
  have hd : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun s => C.J (y + s • (x-y)) - C.J y)
        (C.d.first (y + t • (x-y)) (x-y)) t :=
    fun t ht => (C.d.deriv _ _ t (segment hx hy ht)).sub_const _
  have hb (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      |C.d.first (y + t • (x-y)) (x-y)| ≤ C.K * radius C.H x ^ 2 := by
    have h := C.first_line x hx (x-y) t ht
    rw [hz, sub_zero] at h
    refine h.trans ?_
    change C.K * radius C.H x * radius C.H x * t ≤ _
    rw [mul_assoc C.K, ← sq]
    exact mul_le_of_le_one_right (mul_nonneg C.hK (sq_nonneg _)) ht.2
  have h := abs_line (by simp) hd hb 1 (right_mem_Icc.mpr zero_le_one)
  simpa only [one_smul, add_sub_cancel, mul_one] using h

/-- The projected Hessian has a uniform margin since every column of
the projection has nonnegative entries and mass at least 1 / |S|. -/
theorem projected_curv (x : Pair I) (hx : x ∈ Icc (0 : Pair I) 1)
    (u v : Pair I) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (projectedAlong C.H C.d).second x u v ≤
      -(C.a * (1 / (Fintype.card S : ℝ))^2) * mass u * mass v := by
  have hu' := project_nonneg C.H hu
  have hv' := project_nonneg C.H hv
  have hm := mul_le_mul (mass_project C.H C.hH C.hC hu) (mass_project C.H C.hH C.hC hv)
    (mul_nonneg (by positivity) (mass_nonneg hv)) (mass_nonneg hu')
  refine (C.curv _ (project_mem C.H hx) _ _ hu' hv').trans ?_
  linarith only [mul_le_mul_of_nonneg_left hm C.ha]

theorem cutoff_inputs :
    CutoffBounds (projectedAlong C.H C.d) C.d C.dθ (radius C.H)
      (C.a * (1 / (Fintype.card S : ℝ))^2) C.K C.A C.B := by
  refine ⟨C.hK, C.room, C.range, C.projected_curv, ?_, C.gap, C.first_gap,
    C.firstCutoff, C.secondCutoff⟩
  intro x hx u v hu hv
  have hS : (1 : ℝ) ≤ Fintype.card S := by exact_mod_cast Fintype.card_pos (α := S)
  have h₁ := (div_le_one (by positivity : (0 : ℝ) < Fintype.card S)).mpr hS
  have h₂ : (1 / (Fintype.card S : ℝ)) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) h₁
  have h₃ := mul_le_of_le_one_right C.ha h₂
  exact (C.curv x hx u v hu hv).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (neg_le_neg h₃) (mass_nonneg hu)) (mass_nonneg hv))

theorem dr : DR C.J := by
  apply dr_of_hessian _ C.d
  intro x hx u v hu hv
  exact (C.curv x hx u v hu hv).trans (mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr C.ha) (mass_nonneg hu)) (mass_nonneg hv))

theorem dr_diag : DR (fun w => C.J (w,w)) := by
  intro x y v hx hxy hv hy
  exact C.dr (x,x) (y,y) (v,v) ⟨hx,hx⟩ ⟨hxy,hxy⟩ ⟨hv,hv⟩ ⟨hy,hy⟩

/-- The construction carries the reference, the positive band of literal
agreement, and the hidden value into the adaptive-query theorem. -/
def flat : Flat I S where
  H := C.H
  hH := C.hH
  hC := C.hC
  J u v := cutoff (C.J ∘ project C.H) C.J C.θ (u,v)
  ref w := C.J (w,w)
  dr := cutoff_dr _ _ _ _ _ _ _ _ _ _ _ C.cutoff_inputs
  dr0 := C.dr_diag
  U := C.U
  diag := C.diag
  ζ := C.ζ
  hU := C.hW.trans_le (C.bounds (1,0)
    (box (fun _ => ⟨zero_le_one, le_rfl⟩) (fun _ => ⟨le_rfl, zero_le_one⟩))).2
  hdiag :=
    (C.bounds (0,0) (box (fun _ => ⟨le_rfl, zero_le_one⟩)
      (fun _ => ⟨le_rfl, zero_le_one⟩))).1.trans
        (C.maximum 0 fun j => ⟨le_rfl, (density_bounds (C.H j)).1⟩)
  hζ := C.hζ
  hW := by rw [cutoff_one C.far]; exact C.hW
  bounds u v hu hv :=
    cutoff_bounds (C.bounds _ (project_mem C.H (box hu hv))) (C.bounds _ (box hu hv))
      (C.range _ (box hu hv))
  nonneg w hw := (C.bounds _ (box hw hw)).1
  maximum := C.maximum
  agree u v hu hv close := cutoff_zero (C.near _ (box hu hv) close)

theorem score_flat : C.flat.score = C.score := by
  change C.diag / cutoff (C.J ∘ project C.H) C.J C.θ (1,0) = _
  rw [cutoff_one C.far]
  rfl

end Data

def Analytical (scores : Set ℝ) : Prop :=
  ∀ r ∈ scores, ∃ (I S : Type) (_ : Fintype I) (_ : Nonempty I) (_ : Fintype S)
    (_ : AddGroup S) (_ : DecidableEq S) (C : Data I S), C.score = r

theorem subset_flat {scores : Set ℝ} (h : Analytical scores) : scores ⊆ flatScores := by
  intro r hr
  obtain ⟨I,S,fi,ni,fs,ad,de,C,hC⟩ := h r hr
  exact ⟨I,S,fi,ni,fs,ad,de,C.flat,C.score_flat.trans hC⟩

theorem flatten {scores : Set ℝ} (h : Analytical scores) : Hardness.Flatten scores :=
  fun r hr _ hlt => ⟨r, subset_flat h hr, hlt⟩

end Tight.Smoothing
