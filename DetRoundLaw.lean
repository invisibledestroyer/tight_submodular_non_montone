import ProductInc

/-! Harris's inequality for finite increasing laws. The sampler can retain
only joint outcomes once positive association has been established. -/
namespace Tight.DetRound
open Finset Sampling
variable {Ω Γ X Y I : Type} [Fintype Ω] [Fintype Γ] [Preorder X] [Preorder Y]

def AssociatedAt (μ : Ω → ℝ) (Z : Ω → X) : Prop :=
  ∀ a b : X → ℝ, Monotone a → Antitone b →
    (∑ w, μ w * (a (Z w) * b (Z w))) ≤
      (∑ w, μ w * a (Z w)) * (∑ w, μ w * b (Z w))

abbrev Associated (μ : Ω → ℝ) (Z : Ω → Finset I) := AssociatedAt μ Z
variable {μ : Ω → ℝ} {p : Γ → ℝ} {Z : Ω → X} {W : Γ → Y}

theorem AssociatedAt.map (ha : AssociatedAt μ Z) {g : X → Y} (hg : Monotone g) :
    AssociatedAt μ (fun w => g (Z w)) :=
  fun _ _ h₁ h₂ => ha _ _ (h₁.comp hg) (h₂.comp_monotone hg)

theorem AssociatedAt.prod (ha : AssociatedAt μ Z) (hb : AssociatedAt p W)
    (hμ : ∀ w, 0 ≤ μ w) (hp : ∀ w, 0 ≤ p w) :
    AssociatedAt (fun w : Ω × Γ => μ w.1 * p w.2) (fun w => (Z w.1,W w.2)) := by
  intro a b h₁ h₂
  let A := fun x => ∑ y, p y * a (x,W y)
  let B := fun x => ∑ y, p y * b (x,W y)
  have hm : Monotone A := fun x z hx => sum_le_sum (fun y _ =>
    mul_le_mul_of_nonneg_left (h₁ (show (x,W y) ≤ (z,W y) from ⟨hx,le_rfl⟩)) (hp y))
  have hn : Antitone B := fun x z hx => sum_le_sum (fun y _ =>
    mul_le_mul_of_nonneg_left (h₂ (show (x,W y) ≤ (z,W y) from ⟨hx,le_rfl⟩)) (hp y))
  simp only [Fintype.sum_prod_type,mul_assoc,← mul_sum]
  refine le_trans ?_ (ha A B hm hn)
  exact sum_le_sum fun w _ => mul_le_mul_of_nonneg_left
    (hb (fun x => a (Z w,x)) (fun x => b (Z w,x))
      (fun _ _ h => h₁ ⟨le_rfl,h⟩) (fun _ _ h => h₂ ⟨le_rfl,h⟩)) (hμ w)

theorem ordered [LinearOrder Ω] (hμ : ∀ w, 0 ≤ μ w) (hu : ∑ w, μ w = 1) :
    AssociatedAt μ id := by
  intro a b ha hb
  have pair (x y : Ω) :
      a x*b x + a y*b y ≤ a x*b y + a y*b x := by
    rcases le_total x y with h|h
    · linarith only [mul_nonneg (sub_nonneg.mpr (ha h)) (sub_nonneg.mpr (hb h))]
    linarith only [mul_nonneg (sub_nonneg.mpr (ha h)) (sub_nonneg.mpr (hb h))]
  have row (x : Ω) :
      a x*b x + (∑ y, μ y * (a y*b y)) ≤
      a x * (∑ y, μ y * b y) + (∑ y, μ y * a y) * b x := by
    have h := sum_le_sum (s := univ) (fun y _ => mul_le_mul_of_nonneg_left (pair x y) (hμ y))
    simp only [mul_add,sum_add_distrib,← sum_mul,hu,one_mul] at h
    calc
      _ ≤ _ := h
      _ = _ := by
        rw [mul_sum,sum_mul]
        exact congrArg₂ (· + ·) (sum_congr rfl (fun _ _ => by ring))
          (sum_congr rfl (fun _ _ => by ring))
  have h := sum_le_sum (s := univ) (fun x _ => mul_le_mul_of_nonneg_left (row x) (hμ x))
  simp only [mul_add,sum_add_distrib,← sum_mul,hu,one_mul] at h
  have e (c : ℝ) (g : Ω → ℝ) : (∑ i, μ i * (g i * c)) = (∑ i, μ i*g i) * c := by
    simp only [← mul_assoc,← sum_mul]
  have e' (c : ℝ) (g : Ω → ℝ) : (∑ i, μ i * (c * g i)) = c * ∑ i, μ i*g i := by
    rw [mul_sum]
    exact sum_congr rfl (fun _ _ => by ring)
  simp only [id_eq]
  rw [e,e'] at h
  linarith only [h]

variable [DecidableEq I] {l : List I} {z : I → ℝ}

lemma draw_harris (hz : ProbVec z) (a b : Finset I → ℝ) (ha : Monotone a) (hb : Antitone b) :
    draw l z (fun S => a S*b S) ≤ draw l z a * draw l z b := by
  induction l generalizing a b with
  | nil => exact le_rfl
  | cons i l ih =>
    have ht := sub_nonneg.mpr (hz i).2
    have hp := (hz i).1
    have h₁ : Monotone (trial (z i) i a) := fun _ _ h =>
      add_le_add (mul_le_mul_of_nonneg_left (ha h) ht)
        (mul_le_mul_of_nonneg_left (ha (insert_subset_insert i h)) hp)
    rw [draw,draw,draw]
    apply le_trans _ (ih _ _ h₁ (trial_anti hb _ (hz i)))
    apply draw_mono hz
    intro S
    have hS := subset_insert i S
    unfold trial
    linarith only [mul_nonneg (mul_nonneg ht hp)
      (mul_nonneg (sub_nonneg.mpr (ha hS)) (sub_nonneg.mpr (hb hS)))]

theorem independent [Fintype I] (hl : l.Nodup) (hz : ProbVec z) :
    Associated (mass l z) (id : Finset I → Finset I) := by
  intro a b ha hb
  have h := product_law (z := z) hl
  exact (h (fun S => a S*b S)).le.trans ((draw_harris hz a b ha hb).trans_eq
    (congrArg₂ (· * ·) (h a).symm (h b).symm))

end Tight.DetRound
#print axioms Tight.DetRound.AssociatedAt.prod
#print axioms Tight.DetRound.ordered
#print axioms Tight.DetRound.independent
