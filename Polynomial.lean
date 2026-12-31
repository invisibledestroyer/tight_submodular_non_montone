import Certificate
import Flatten

/-!
# Uniform differential estimates for strict rational certificates

The polynomial grammar is closed under actual coordinate differentiation.
Taking a second directional derivative gives the matrix expansion, with
indices ordered by the first and second directions. Compactness is used
only for continuous scalar functions on the closed unit box.
-/
noncomputable section
namespace Tight.Polynomial
open Certificate Hessian Smoothing Blocks Set

variable {I S : Type} {f : Pair I → ℝ}

lemma continuous_poly (hf : RatPoly f) : Continuous f := by
  induction hf with
  | rational => exact continuous_const
  | left i => exact (continuous_apply i).comp continuous_fst
  | right i => exact (continuous_apply i).comp continuous_snd
  | add _ _ h₁ h₂ => exact h₁.add h₂
  | sub _ _ h₁ h₂ => exact h₁.sub h₂
  | mul _ _ h₁ h₂ => exact h₁.mul h₂

variable [DecidableEq I]

lemma coord_axis (i j : I ⊕ I) : coord (axis i) j = if j = i then 1 else 0 := by
  cases i <;> cases j <;> simp [coord,axis]

variable [Fintype I]

private lemma gradient (hf : RatPoly f) :
    ∃ g : I ⊕ I → Pair I → ℝ, (∀ i, RatPoly (g i)) ∧
      ∀ (x u : Pair I) (t : ℝ), HasDerivAt (fun s : ℝ => f (x + s • u))
        (∑ i, g i (x + t • u) * coord u i) t := by
  induction hf with
  | rational q =>
    refine ⟨fun _ _ => 0, fun _ => by simpa using (RatPoly.rational (I := I) 0), ?_⟩
    intro x u t
    simpa using hasDerivAt_const t (q : ℝ)
  | left i =>
    refine ⟨fun j _ => if j = .inl i then 1 else 0, ?_, ?_⟩
    · intro j
      by_cases hj : j = .inl i
      · simpa [hj] using (RatPoly.rational (I := I) 1)
      · simpa [hj] using (RatPoly.rational (I := I) 0)
    · intro x u t
      simpa [ite_mul,coord] using ((hasDerivAt_id' t).mul_const (u.1 i)).const_add (x.1 i)
  | right i =>
    refine ⟨fun j _ => if j = .inr i then 1 else 0, ?_, ?_⟩
    · intro j
      by_cases hj : j = .inr i
      · simpa [hj] using (RatPoly.rational (I := I) 1)
      · simpa [hj] using (RatPoly.rational (I := I) 0)
    · intro x u t
      simpa [ite_mul,coord] using ((hasDerivAt_id' t).mul_const (u.2 i)).const_add (x.2 i)
  | add _ _ h₁ h₂ =>
    obtain ⟨g,hg,dg⟩ := h₁
    obtain ⟨k,hk,dk⟩ := h₂
    refine ⟨fun i x => g i x + k i x, fun i => (hg i).add (hk i), ?_⟩
    intro x u t
    simpa only [add_mul,Finset.sum_add_distrib] using (dg x u t).add (dk x u t)
  | sub _ _ h₁ h₂ =>
    obtain ⟨g,hg,dg⟩ := h₁
    obtain ⟨k,hk,dk⟩ := h₂
    refine ⟨fun i x => g i x - k i x, fun i => (hg i).sub (hk i), ?_⟩
    intro x u t
    simpa only [sub_mul,Finset.sum_sub_distrib] using (dg x u t).sub (dk x u t)
  | @mul r s hr hs h₁ h₂ =>
    obtain ⟨g,hg,dg⟩ := h₁
    obtain ⟨k,hk,dk⟩ := h₂
    refine ⟨fun i x => g i x * s x + r x * k i x,
      fun i => ((hg i).mul hs).add (hr.mul (hk i)), ?_⟩
    intro x u t
    apply ((dg x u t).mul (dk x u t)).congr_deriv
    simp only [Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring

def first (f : Pair I → ℝ) (x u : Pair I) : ℝ :=
  ∑ i, partialAt f i x * coord u i

def matrix (f : Pair I → ℝ) (x : Pair I) (i j : I ⊕ I) : ℝ :=
  partialAt (partialAt f j) i x

def second (f : Pair I → ℝ) (x u v : Pair I) : ℝ :=
  ∑ i, ∑ j, matrix f x i j * coord u i * coord v j

theorem partials (hf : RatPoly f) :
    (∀ i, RatPoly (partialAt f i)) ∧ ∀ (x u : Pair I) (t : ℝ),
      HasDerivAt (fun s : ℝ => f (x + s • u)) (first f (x + t • u) u) t := by
  obtain ⟨g,hg,dg⟩ := gradient hf
  have he : partialAt f = g := by
    funext i x
    simpa [partialAt,coord_axis,mul_ite] using (dg x (axis i) 0).deriv
  unfold first
  rw [he]
  exact ⟨hg,dg⟩

theorem second_deriv (hf : RatPoly f) (x u v : Pair I) (t : ℝ) :
    HasDerivAt (fun s : ℝ => first f (x + s • u) v) (second f (x + t • u) u v) t := by
  unfold second first
  rw [Finset.sum_comm]
  apply HasDerivAt.fun_sum
  intro j _
  simpa only [first, matrix, Finset.sum_mul] using
    ((partials ((partials hf).1 j)).2 x u t).mul_const (coord v j)

def along (hf : RatPoly f) : Along f where
  first := first f
  second := second f
  deriv x u t _ := (partials hf).2 x u t
  deriv_first x u v t _ := second_deriv hf x u v t

omit [DecidableEq I] [Fintype I] in
private lemma cube_nonempty : (Icc (0 : Pair I) 1).Nonempty :=
  ⟨0, le_rfl, zero_le_one⟩

omit [DecidableEq I] [Fintype I] in
private lemma finite_max {α : Type} [Fintype α] [Nonempty α]
    (g : α → Pair I → ℝ) (hg : ∀ i, Continuous (g i)) :
    ∃ i x, x ∈ Icc (0 : Pair I) 1 ∧ ∀ j y, y ∈ Icc (0 : Pair I) 1 → g j y ≤ g i x := by
  choose x hx hm using fun i => isCompact_Icc.exists_isMaxOn cube_nonempty
    (hg i).continuousOn
  obtain ⟨i,_,hi⟩ := Finset.univ.exists_max_image (fun j => g j (x j)) Finset.univ_nonempty
  exact ⟨i,x i,hx i,fun j _ hy => (hm j hy).trans (hi j (Finset.mem_univ _))⟩

omit [Fintype I] in
theorem value_bound (F : Strict I) :
    ∃ U : ℝ, ∀ x ∈ Icc (0 : Pair I) 1, F.J x ∈ Icc (0 : ℝ) U := by
  obtain ⟨x,_,hx⟩ := isCompact_Icc.exists_isMaxOn cube_nonempty
    (continuous_poly F.rational).continuousOn
  exact ⟨F.J x, fun y hy => ⟨(F.pos y hy).le,hx hy⟩⟩

variable [Nonempty I]

theorem matrix_margins (F : Strict I) :
    ∃ a K : ℝ, 0 < a ∧ 0 ≤ K ∧ ∀ x ∈ Icc (0 : Pair I) 1, ∀ i j,
      |matrix F.J x i j| ≤ K ∧ matrix F.J x i j ≤ -a := by
  let g := fun (ij : (I ⊕ I) × (I ⊕ I)) (x : Pair I) => matrix F.J x ij.1 ij.2
  have h : ∀ ij, Continuous (g ij) := fun ij =>
    continuous_poly ((partials ((partials F.rational).1 ij.2)).1 ij.1)
  obtain ⟨ij,x,hx,hm⟩ := finite_max g h
  obtain ⟨kl,y,_,hn⟩ := finite_max (fun ij z => |g ij z|) (fun ij => (h ij).abs)
  have hs : g ij x < 0 := F.hessian ij.2 ij.1 x hx
  refine ⟨-g ij x, |g kl y|, neg_pos.mpr hs, abs_nonneg _, ?_⟩
  intro z hz i j
  rw [neg_neg]
  exact ⟨hn (i,j) z hz, hm (i,j) z hz⟩

omit [Nonempty I] in
theorem matrix_abs {x : Pair I} {K : ℝ} (h : ∀ i j, |matrix f x i j| ≤ K)
    (u v : Pair I) : |second f x u v| ≤ K * size u * size v := by
  unfold second size
  rw [Finset.mul_sum _ _ K, Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro j _
  rw [abs_mul,abs_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h i j)
    (abs_nonneg _)) (abs_nonneg _)

variable [Fintype S] [AddGroup S]

omit [Nonempty I] in
theorem projected_balance (F : Strict I) (H : I → Finset S)
    (hq : ∀ i, density (H i) = (F.q i : ℝ)) (x : Pair I) (hx : x ∈ Icc (0 : Pair I) 1)
    (u : Pair I) : first F.J (project H x) u = first F.J (project H x) (project H u) := by
  let w := (project H x).1
  have hm := project_mem H hx
  have hw : w ∈ Icc (0 : I → ℝ) 1 := ⟨hm.1.1,hm.2.1⟩
  change first F.J (w,w) u = first F.J (w,w) (project H u)
  unfold first
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [coord, Sum.elim_inl, Sum.elim_inr, project, hq]
  linarith only [congrArg (fun z : ℝ => z * (u.1 i - u.2 i)) (F.balance i w hw)]

/-- All estimates for J in Smoothing.Data, before choosing a cutoff.
The curvature margin a is strictly positive. -/
theorem estimates (F : Strict I) (H : I → Finset S)
    (hq : ∀ i, density (H i) = (F.q i : ℝ)) :
    ∃ (d : Along F.J) (a K U : ℝ), 0 < a ∧ 0 ≤ K ∧
      (∀ x ∈ Icc (0 : Pair I) 1, F.J x ∈ Icc (0 : ℝ) U) ∧
      (∀ x ∈ Icc (0 : Pair I) 1, ∀ u, d.first (project H x) u =
        d.first (project H x) (project H u)) ∧
      (∀ x ∈ Icc (0 : Pair I) 1, ∀ u v, |d.second x u v| ≤ K * size u * size v) ∧
      (∀ x ∈ Icc (0 : Pair I) 1, ∀ u v, 0 ≤ u → 0 ≤ v →
        d.second x u v ≤ -a * mass u * mass v) := by
  obtain ⟨a,K,ha,hK,h⟩ := matrix_margins F
  obtain ⟨U,hU⟩ := value_bound F
  refine ⟨along F.rational,a,K,U,ha,hK,hU,projected_balance F H hq,?_,?_⟩
  · exact fun x hx => matrix_abs (f := F.J) (x := x) (fun i j => (h x hx i j).1)
  · exact fun x hx _ _ hu hv => matrix_bound (matrix F.J x)
      (fun i j => (h x hx i j).2) hu hv

end Tight.Polynomial
