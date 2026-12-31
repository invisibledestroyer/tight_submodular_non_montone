import SearchExchange
import LocalBounds
import ProductGrad
import Concentration

/-! Two-sided concentration for the actual independent sparse color law (§6.4). -/
noncomputable section
namespace Tight.SearchBound
open Finset Sampling

variable {r : ℝ}

private lemma bernstein (hr : 0 ≤ r ∧ r ≤ 1) (t : ℝ) :
    (1-r) * Real.exp ((-r)*t) + r * Real.exp ((1-r)*t) ≤ Real.exp (t^2/2) := by
  have a : |(-r)| ≤ 1 := by rw [abs_neg,abs_of_nonneg hr.1]; exact hr.2
  have b : |1-r| ≤ 1 := by rw [abs_of_nonneg (sub_nonneg.mpr hr.2)]; linarith [hr.1]
  apply le_trans _ (Real.cosh_le_exp_half_sq t)
  linarith only [mul_le_mul_of_nonneg_left (Real.exp_mul_le_cosh_add_mul_sinh a t)
    (sub_nonneg.mpr hr.2),mul_le_mul_of_nonneg_left
      (Real.exp_mul_le_cosh_add_mul_sinh b t) hr.1]

private def moment {I : Type} (r t : ℝ) (k : ℕ) (O : Finset I) :=
  Real.exp (((O.card:ℝ) - r*k)*t)

private lemma moment_bound {I : Type} [DecidableEq I] {l : List I}
    (hl : l.Nodup) (hr : 0 ≤ r ∧ r ≤ 1) (t : ℝ) :
    draw l (fun _ => r) (moment r t l.length) ≤ Real.exp ((l.length:ℝ)*(t^2/2)) := by
  induction l with
  | nil => simp [draw,moment]
  | cons i l ih =>
    obtain ⟨hi,ht⟩ := List.nodup_cons.mp hl
    let w := (1-r)*Real.exp ((-r)*t) + r*Real.exp ((1-r)*t)
    have eq : draw l (fun _ => r) (trial r i (moment r t (i::l).length)) =
        draw l (fun _ => r) (fun O => w * moment r t l.length O) := by
      apply draw_excludes hi
      intro O ho
      simp only [trial,moment,List.length_cons,card_insert_of_notMem ho,Nat.cast_add,Nat.cast_one,w]
      rw [add_mul,mul_assoc,mul_assoc r,← Real.exp_add,← Real.exp_add]
      ring_nf
    rw [draw,eq,draw_scalar,List.length_cons,Nat.cast_add,Nat.cast_one,
      add_mul (l.length:ℝ),one_mul,Real.exp_add,mul_comm (Real.exp _)]
    exact mul_le_mul (bernstein hr t) (ih ht)
      (draw_nonneg (fun _ => (Real.exp_pos _).le) (fun _ => hr)) (Real.exp_pos _).le

variable {h : ℕ} {l : List (Fin h)} {ν : ℝ}

private lemma test (hh : 0 < h) (hν : 0 ≤ ν) (hr : 0 ≤ r) (O : Finset (Fin h)) :
    bad ν r (LocalBound.fraction O) * Real.exp ((ν*r)*h*(ν*r)) ≤
      moment r (ν*r) h O + moment r (-(ν*r)) h O := by
  unfold bad moment
  split
  · rename_i he
    rw [one_mul]
    have hp : (0:ℝ) < h := by exact_mod_cast hh
    have hnr := mul_nonneg hν hr
    have ha := mul_le_mul_of_nonneg_right he.le hp.le
    rw [LocalBound.fraction, Fintype.card_fin] at ha
    have ha' : ν*r*h ≤ |(O.card:ℝ)-r*h| := by
      calc
        _ ≤ |(O.card:ℝ)/h-r| * h := ha
        _ = _ := by
          conv_lhs => rhs; rw [← abs_of_nonneg hp.le]
          rw [← abs_mul,sub_mul,div_mul_cancel₀ _ hp.ne']
    rcases le_total 0 ((O.card:ℝ)-r*h) with hx|hx
    · rw [abs_of_nonneg hx] at ha'
      exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ha' hnr)).trans
        (le_add_of_nonneg_right (Real.exp_pos _).le)
    rw [abs_of_nonpos hx] at ha'
    have he' := mul_le_mul_of_nonneg_right ha' hnr
    rw [neg_mul,← mul_neg] at he'
    exact (Real.exp_le_exp.mpr he').trans (le_add_of_nonneg_left (Real.exp_pos _).le)
  rw [zero_mul]
  exact add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le

/-- Hoeffding bound for a full list of sparse colors, with arbitrary real bias. -/
theorem tail (hl : Full l) (hh : 0 < h) (hn : 0 ≤ ν) (hr : 0 ≤ r ∧ r ≤ 1) :
    (∑ O, mass l (fun _ => r) O * bad ν r (LocalBound.fraction O)) ≤
      2 * Real.exp (-((ν*r)^2/2)*h) := by
  have he : l.toFinset = univ := by ext i; simp [hl.2 i]
  have hlen : l.length = h := by
    rw [← List.toFinset_card_of_nodup hl.1,he,card_univ,Fintype.card_fin]
  have hm (t : ℝ) : (∑ O, mass l (fun _ => r) O * moment r t h O) ≤
      Real.exp ((h:ℝ)*(t^2/2)) := by
    have hx := moment_bound hl.1 hr t
    rw [hlen] at hx
    exact le_trans (le_of_eq (product_law (z := fun _ => r) hl.1 (moment r t h))) hx
  have hp := (product_probabilities (z := fun _ => r) hl.1 (fun _ => hr)).1
  apply (mul_le_mul_iff_left₀ (Real.exp_pos ((ν*r)*h*(ν*r)))).mp
  rw [sum_mul]
  calc
    _ ≤ ∑ O, mass l (fun _ => r) O * (moment r (ν*r) h O + moment r (-(ν*r)) h O) := by
      apply sum_le_sum
      intro O _
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (test hh hn hr.1 O) (hp O)
    _ = (∑ O, mass l (fun _ => r) O * moment r (ν*r) h O) +
        ∑ O, mass l (fun _ => r) O * moment r (-(ν*r)) h O := by
      simp only [mul_add,sum_add_distrib]
    _ ≤ _ := add_le_add (hm (ν*r)) (hm (-(ν*r)))
    _ = _ := by
      rw [neg_sq, mul_assoc (2:ℝ), ← Real.exp_add,
        show -((ν*r)^2/2)*(h:ℝ) + (ν*r)*h*(ν*r) = (h:ℝ)*((ν*r)^2/2) by ring]
      ring

end Tight.SearchBound
#print axioms Tight.SearchBound.tail
