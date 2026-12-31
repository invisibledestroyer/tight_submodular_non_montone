import LocalBounds
import ProductGrad

/-! Partial derivatives and opening/closing identities for the sparse colors. -/
noncomputable section
namespace Tight.LocalBound
open Finset Compare Sampling
variable {C : Type} [DecidableEq C] {l : List C}

lemma draw_cons (l : List C) (x : C → ℝ) (g : Finset C → ℝ) (i : C) :
    draw (i::l) x g =
      (1-x i)*draw l x g + x i*draw l x (fun O => g (insert i O)) := by
  rw [draw]
  exact draw_linear (f := g) (g := fun O => g (insert i O)) _ _

lemma partial_cons (l : List C) (x : C → ℝ) (g : Finset C → ℝ)
    (i k : C) (hk : k ≠ i) :
    partialValue (i::l) g x k =
      (1-x i)*partialValue l g x k +
      x i*partialValue l (fun O => g (insert i O)) x k := by
  simp only [partialValue,draw_cons,Function.update_of_ne hk.symm]
  ring

theorem draw_deriv {b : ℝ} {p : ℝ → C → ℝ} {d : C → ℝ}
    (hp : ∀ i, HasDerivAt (fun t => p t i) (d i) b)
    (hl : l.Nodup) (g : Finset C → ℝ) :
    HasDerivAt (fun t => draw l (p t) g)
      (∑ k ∈ l.toFinset, d k * partialValue l g (p b) k) b := by
  induction l generalizing g with
  | nil => simpa only [draw,List.toFinset_nil,sum_empty] using hasDerivAt_const b (g ∅)
  | cons i l ih =>
    obtain ⟨hi,hL⟩ := List.nodup_cons.mp hl
    let h := fun O => g (insert i O)
    have dx := (((hp i).const_sub 1).mul (ih hL g)).add ((hp i).mul (ih hL h))
    have hi' : i ∉ l.toFinset := by simpa
    have hg : partialValue (i::l) g (p b) i = draw l (p b) h - draw l (p b) g := by
      rw [partial_erased (List.nodup_cons.mpr ⟨hi,hL⟩) List.mem_cons_self,
        List.erase_cons_head]
      have e := draw_linear (l := l) (z := p b) (f := h) (g := g) 1 (-1)
      simpa only [one_mul,neg_one_mul,← sub_eq_add_neg,h] using e
    have hrest :
        (∑ k ∈ l.toFinset, d k * partialValue (i::l) g (p b) k) =
        (1-p b i)*(∑ k ∈ l.toFinset, d k * partialValue l g (p b) k) +
        p b i * (∑ k ∈ l.toFinset, d k * partialValue l h (p b) k) := by
      rw [mul_sum,mul_sum,← sum_add_distrib]
      apply sum_congr rfl
      intro k hk
      have he : k ≠ i := by rintro rfl; contradiction
      rw [partial_cons _ _ _ _ _ he]
      unfold h
      ring
    simp only [draw_cons, List.toFinset_cons, sum_insert hi', hg, hrest]
    change HasDerivAt
      (fun t => (1-p t i) * draw l (p t) g + p t i * draw l (p t) h) _ b
    convert dx using 1
    ring

variable [Fintype C]

theorem draw_slope (hl : Full l) (g : Finset C → ℝ) (η q M b : ℝ) :
    HasDerivAt (fun t => draw l (fun _ => (η+q*t)/M) g)
      ((q/M) * ∑ k, partialValue l g (fun _ => (η+q*b)/M) k) b := by
  have eq : l.toFinset = univ := by ext i; simp [hl.2 i]
  have hd : HasDerivAt (fun t => (η+q*t)/M) (q/M) b := by
    simpa using (((hasDerivAt_id' b).const_mul q).const_add η).div_const M
  have he := draw_deriv (p := fun t _ => (η+q*t)/M) (d := fun _ => q/M) (fun _ => hd) hl.1 g
  rw [eq,← mul_sum] at he
  exact he

theorem close_bit (hl : Full l) (g : Finset C → ℝ) (x : C → ℝ) (i : C) :
    (∑ O, mass l x O * (g O - g (O.erase i))) = x i * partialValue l g x i := by
  have hd := product_law (z := x) hl.1 (fun O => g O - g (O.erase i))
  simp only [id_eq] at hd
  rw [hd,partial_erased hl.1 (hl.2 i),draw_order (List.perm_cons_erase (hl.2 i)),
    draw,← draw_scalar]
  apply draw_excludes hl.1.not_mem_erase
  intro O ho
  simp [trial,ho]

theorem open_bit (hl : Full l) (g : Finset C → ℝ) (x : C → ℝ) (i : C) :
    (∑ O, mass l x O * (g (insert i O) - g O)) =
      (1-x i) * partialValue l g x i := by
  have hd := product_law (z := x) hl.1 (fun O => g (insert i O) - g O)
  simp only [id_eq] at hd
  rw [hd,partial_erased hl.1 (hl.2 i),draw_order (List.perm_cons_erase (hl.2 i)),
    draw,← draw_scalar]
  apply draw_excludes hl.1.not_mem_erase
  intro O ho
  simp [trial]

theorem close_avg (hl : Full l) (g : Finset C → ℝ) (r : ℝ) :
    (∑ O, mass l (fun _ => r) O * ∑ k, (g O - g (O.erase k))) =
      r * ∑ k, partialValue l g (fun _ => r) k := by
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun k _ => close_bit hl g _ k

theorem open_avg (hl : Full l) (g : Finset C → ℝ) (r : ℝ) :
    (∑ O, mass l (fun _ => r) O * ∑ k, (g (insert k O) - g O)) =
      (1-r) * ∑ k, partialValue l g (fun _ => r) k := by
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun k _ => open_bit hl g _ k

/-- Equation (6.4). -/
theorem slope_open (hl : Full l) (g : Finset C → ℝ)
    (η q M b : ℝ) (hM : M ≠ 0) (ht : M - (η+q*b) ≠ 0) :
    HasDerivAt (fun t => draw l (fun _ => (η+q*t)/M) g)
      ((q/(M-(η+q*b))) *
        (∑ O, mass l (fun _ => (η+q*b)/M) O * ∑ k, (g (insert k O) - g O))) b := by
  rw [open_avg hl]
  convert draw_slope hl g η q M b using 1
  field_simp

variable {I : Type*} [DecidableEq I] {f : Finset I → ℝ} {r : ℝ}
def payoff (f : Finset I → ℝ) (D W : Finset I) (c : I → C) (O : Finset C) :=
  f (sample D W c O)

theorem close_mean (hl : Full l) (hf : Submodular f) (D W : Finset I)
    (c : I → C) (hd : Disjoint W D) (hr : 0 ≤ r ∧ r ≤ 1) :
    (∑ O, mass l (fun _ => r) O * ∑ z ∈ W, loss f W (sample D W c O) z) ≤
      r * ∑ k, partialValue l (payoff f D W c) (fun _ => r) k := by
  rw [← close_avg hl]
  exact sum_le_sum fun O _ => mul_le_mul_of_nonneg_left (close_sum hf D W c O hd)
    ((product_probabilities (z := fun _ => r) hl.1 (fun _ => hr)).1 O)

theorem close_slope (hl : Full l) (hf : Submodular f) (D W : Finset I)
    (c : I → C) (hd : Disjoint W D) (η q M b : ℝ) (hq : q ≠ 0)
    (hr : 0 ≤ (η+q*b)/M ∧ (η+q*b)/M ≤ 1) :
    (∑ O, mass l (fun _ => (η+q*b)/M) O * ∑ z ∈ W, loss f W (sample D W c O) z) ≤
      ((η+q*b)/q) * deriv (fun t => draw l (fun _ => (η+q*t)/M) (payoff f D W c)) b := by
  rw [(draw_slope hl _ _ _ _ _).deriv]
  refine (close_mean hl hf D W c hd hr).trans_eq ?_
  rw [← mul_assoc,div_mul_div_comm]
  congr 1
  by_cases hM : M = 0
  · simp [hM]
  field_simp

end Tight.LocalBound
#print axioms Tight.LocalBound.draw_slope
#print axioms Tight.LocalBound.close_mean
#print axioms Tight.LocalBound.slope_open
#print axioms Tight.LocalBound.close_slope
