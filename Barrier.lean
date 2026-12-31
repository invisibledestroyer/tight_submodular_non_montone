import Explicit
import Mathlib.Tactic.LinearCombination

/-!
# A direct bound on the scores of flat certificates

Take k short steps on the public diagonal. Exact agreement allows each
step to be analyzed as a move in the hidden coordinates alone. Two DR
secant inequalities suffice. There is no smoothness or limiting assumption.
-/
noncomputable section
namespace Tight.Hardness
open Blocks Submodular
abbrev Pair (I : Type) := (I → ℝ) × (I → ℝ)
variable {I S : Type} [Fintype S] [AddGroup S] [DecidableEq S]

lemma ray (f : Pair I → ℝ) (hf : DR f) (x d : Pair I) (hx : 0 ≤ x) (hd : 0 ≤ d)
    {k : ℕ} (hk : 0 < k) (h : x + (k:ℝ) • d ≤ 1) :
    (1 - 1/(k:ℝ)) * f x + 1/(k:ℝ) * f (x + (k:ℝ) • d) ≤ f (x + d) := by
  let p := fun i : ℕ => x + (i:ℝ) • d
  have hm : Monotone p := by
    intro i j hij
    exact ⟨fun l => add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) (hd.1 l)) _,
           fun l => add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) (hd.2 l)) _⟩
  have hz : p 0 = x := by simp [p]
  have inc (i : ℕ) : p (i+1) = p i + d := by simp [p,add_smul,add_assoc]
  have sum (i : ℕ) (hi : i ≤ k) :
      f (p i) - f x ≤ i * (f (x + d) - f x) := by
    induction i with
    | zero => simp [hz]
    | succ i ih =>
      have he := hf x (p i) d hx (hz ▸ hm (Nat.zero_le i) : x ≤ p i) hd
        ((inc i).symm.le.trans ((hm hi).trans h))
      rw [inc, Nat.cast_succ]
      linarith only [ih (Nat.le_of_succ_le hi),he]
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  rw [show x + (k:ℝ) • d = p k from rfl]
  field_simp
  linarith only [sum k le_rfl]

def InBox (w : I → ℝ) : Prop := ∀ j, 0 ≤ w j ∧ w j ≤ 1

namespace Flat
variable (F : Flat I S)

omit [AddGroup S] in
theorem at_diag {w : I → ℝ} (hw : InBox w) : F.J w w = F.ref w := by
  refine (F.agree _ _ hw hw (fun j => by simpa using F.hζ)).trans ?_
  congr 1
  funext j
  ring

theorem one_step {k : ℕ} (hk : 0 < k) (ha : 1 / (k:ℝ) < F.ζ)
    {w : I → ℝ} (hw : InBox w) :
    ∃ z : I → ℝ, InBox z ∧
      (∀ j, z j ≤ w j + (1/(k:ℝ)) * density (F.H j)) ∧
      (1 - 1/(k:ℝ)) * F.J 1 w ≤ F.J 1 z ∧
      (1 - 1/(k:ℝ)) * F.ref w + 1/(k:ℝ) * F.J 1 w ≤ F.ref z := by
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  let a : ℝ := 1/k
  have ha0 : 0 ≤ a := by unfold a; positivity
  have ha1 : a ≤ 1 := by unfold a; exact (div_le_one (by linarith)).mpr hk1
  have inv : (k:ℝ) * a = 1 := by unfold a; field_simp
  let q := fun j => density (F.H j)
  have hq : InBox q := fun j => density_bounds _
  let d := fun j => a * (1 - w j)
  let e := fun j => q j * d j
  let z := w + e
  have hd : ∀ j, 0 ≤ d j ∧ d j ≤ 1 - w j ∧ d j ≤ a := by
    intro j
    exact ⟨mul_nonneg ha0 (sub_nonneg.mpr (hw j).2),
      mul_le_of_le_one_left (sub_nonneg.mpr (hw j).2) ha1,
      mul_le_of_le_one_right ha0 (by linarith [(hw j).1])⟩
  have he : ∀ j, 0 ≤ e j ∧ e j ≤ d j := fun j =>
    ⟨mul_nonneg (hq j).1 (hd j).1, mul_le_of_le_one_left (hd j).1 (hq j).2⟩
  have hz : InBox z := by
    intro j
    change 0 ≤ w j + e j ∧ w j + e j ≤ 1
    constructor <;> linarith only [(hw j).1,(hd j).2.1,(he j).1,(he j).2]
  refine ⟨z,hz,?_,?_,?_⟩
  · intro j
    simp only [z,Pi.add_apply,e]
    exact add_le_add_right ((mul_le_mul_of_nonneg_left (hd j).2.2
      (hq j).1).trans_eq (mul_comm _ _)) _
  · let y := fun j => w j + q j * (1 - w j)
    have hy : InBox y := by
      intro j
      unfold y
      have h1 := sub_nonneg.mpr (hw j).2
      constructor
      · exact add_nonneg (hw j).1 (mul_nonneg (hq j).1 h1)
      · linarith only [mul_le_of_le_one_left h1 (hq j).2]
    have eq : ((1,w) : Pair I) + (k:ℝ) • (0,e) = (1,y) := by
      apply Prod.ext
      · simp
      · funext j
        change w j + (k:ℝ) * (q j * (a * (1-w j))) = w j + q j * (1-w j)
        linear_combination q j * (1 - w j) * inv
    have h := ray _ F.dr (1,w) (0,e) ⟨zero_le_one,fun j => (hw j).1⟩
      ⟨le_rfl,fun j => (he j).1⟩ hk (by rw [eq]; exact ⟨le_rfl,fun j => (hy j).2⟩)
    rw [eq,show ((1,w) : Pair I) + (0,e) = (1,z) by simp [z]] at h
    have hp := mul_nonneg ha0 (F.bounds 1 y (fun _ => ⟨zero_le_one,le_rfl⟩) hy).1
    exact le_trans (le_add_of_nonneg_right hp) h
  · have eq : ((w,w) : Pair I) + (k:ℝ) • (d,0) = (1,w) := by
      apply Prod.ext
      · funext j
        change w j + (k:ℝ) * (a * (1-w j)) = 1
        rw [← mul_assoc,inv]
        ring
      · simp
    have h := ray _ F.dr (w,w) (d,0) ⟨fun j => (hw j).1,fun j => (hw j).1⟩
      ⟨fun j => (hd j).1,le_rfl⟩ hk (by rw [eq]; exact ⟨le_rfl,fun j => (hw j).2⟩)
    rw [eq,show ((w,w) : Pair I) + (d,0) = (w+d,w) by simp] at h
    have hu : InBox (w+d) := by
      intro j
      simp only [Pi.add_apply]
      constructor <;> linarith only [(hw j).1,(hd j).1,(hd j).2.1]
    have heq : F.J (w+d) w = F.ref z := by
      refine (F.agree _ _ hu hw (fun j => ?_)).trans ?_
      · rw [Pi.add_apply,add_sub_cancel_left,abs_of_nonneg (hd j).1]
        exact lt_of_le_of_lt (hd j).2.2 ha
      · congr 1
        funext j
        change q j * (w j + d j) + (1-q j)*w j = w j + q j * d j
        ring
    rw [← F.at_diag hw,← heq]
    exact h
/-- A simultaneous invariant for the public and hidden values. -/
theorem march {k : ℕ} (hk : 1 < k) (ha : 1 / (k:ℝ) < F.ζ) (t : ℕ) :
    let a : ℝ := 1/k
    let b := 1 - a
    ∃ w : I → ℝ, InBox w ∧ (∀ j, w j ≤ t*a*density (F.H j)) ∧
      b^t * F.J 1 0 ≤ F.J 1 w ∧ (t*a)*(b^t * F.J 1 0) ≤ b * F.ref w := by
  let a : ℝ := 1/k
  let b := 1-a
  have hk' : (1:ℝ) < k := by exact_mod_cast hk
  have ha0 : 0 ≤ a := by unfold a; positivity
  have hb : 0 ≤ b := sub_nonneg.mpr ((div_le_one (by linarith)).mpr hk'.le)
  induction t with
  | zero =>
    refine ⟨0, fun _ => ⟨le_rfl,zero_le_one⟩, by simp, by simp, ?_⟩
    simpa [b,a] using mul_nonneg hb (F.nonneg 0 (fun _ => ⟨le_rfl,zero_le_one⟩))
  | succ t ih =>
    obtain ⟨w,hw,hu,h1,h2⟩ := ih
    obtain ⟨z,hz,hu',h1',h2'⟩ := F.one_step (by omega) ha hw
    refine ⟨z,hz,?_,?_,?_⟩
    · intro j
      rw [Nat.cast_succ]
      linarith only [hu j,hu' j]
    · rw [pow_succ',mul_assoc]
      exact (mul_le_mul_of_nonneg_left h1 hb).trans h1'
    · rw [pow_succ',Nat.cast_succ]
      change (t+1:ℝ)*a*(b*b^t * F.J 1 0) ≤ b * F.ref z
      have h3 : b * F.ref w + a * F.J 1 w ≤ F.ref z := h2'
      linarith only [mul_le_mul_of_nonneg_left h2 hb,
        mul_le_mul_of_nonneg_left h1 (mul_nonneg hb ha0),
        mul_le_mul_of_nonneg_left h3 hb]

theorem factor {k : ℕ} (hk : 1 < k) (ha : 1 / (k:ℝ) < F.ζ) :
    (1 - 1/(k:ℝ))^(k-1) ≤ F.score := by
  have hk' : (1:ℝ) < k := by exact_mod_cast hk
  have hb : 0 < 1-1/(k:ℝ) := sub_pos.mpr ((div_lt_one (by linarith)).mpr hk')
  obtain ⟨w,hw,hu,_,h⟩ := F.march hk ha k
  have he : (k:ℝ)*(1/k) = 1 := by field_simp
  simp only [he,one_mul] at hu h
  have hd := F.maximum w (fun j => ⟨(hw j).1,hu j⟩)
  rw [score,le_div_iff₀ F.hW]
  apply le_of_mul_le_mul_left _ hb
  rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hk.le]
  exact h.trans (mul_le_mul_of_nonneg_left hd hb.le)

theorem e_factor {k : ℕ} (hk : 1 < k) :
    Real.exp (-1) ≤ (1 - 1/(k:ℝ))^(k-1) := by
  have h1 : (1:ℝ) < k := by exact_mod_cast hk
  have h0 : (0:ℝ) < k - 1 := sub_pos.mpr h1
  have h2 : 0 ≤ 1 - 1/(k:ℝ) := sub_nonneg.mpr ((div_le_one (by linarith)).mpr h1.le)
  have h3 : 1 ≤ Real.exp (1 / ((k:ℝ)-1)) * (1 - 1/(k:ℝ)) := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
      (Real.add_one_le_exp (1 / ((k:ℝ)-1))) h2)
    field_simp
    ring
  have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) h3 (k-1)
  rw [one_pow,mul_pow, ← Real.exp_nat_mul, Nat.cast_sub hk.le,Nat.cast_one,
    mul_one_div, div_self h0.ne'] at h
  rw [Real.exp_neg, ← one_div,div_le_iff₀ (Real.exp_pos _), mul_comm]
  exact h

theorem score_lower : Real.exp (-1) ≤ F.score := by
  obtain ⟨k,hk⟩ := exists_nat_gt (max 1 (1/F.ζ))
  obtain ⟨h1,h2⟩ := max_lt_iff.mp hk
  have hk' : 1 < k := by exact_mod_cast h1
  have he : 1 / (k:ℝ) < F.ζ := by
    rw [div_lt_iff₀ (by linarith)]
    rw [mul_comm]
    exact (div_lt_iff₀ F.hζ).mp h2
  exact (e_factor hk').trans (F.factor hk' he)

end Flat

theorem flat_bracket :
    Real.exp (-1) ≤ flatThreshold ∧ flatThreshold ≤ 1/2 := by
  refine ⟨flat_glb.2 ?_,flat_le_half⟩
  rintro _ ⟨I,S,fi,ni,fs,ad,de,F,rfl⟩
  exact F.score_lower

end Tight.Hardness
