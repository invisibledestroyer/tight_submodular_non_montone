import LocalBoundPayoff

/-! Conditioning on the open colors and successively separating their elements. -/
noncomputable section
namespace Tight.LocalBound
open Finset Compare Sampling
variable {I C : Type} [DecidableEq I] [DecidableEq C]
    {l : List C} {m : List I} {f : Finset I → ℝ} {r : ℝ}

def level (D W : Finset I) (c : I → C) (L : Finset C) (r : ℝ) (i : I) : ℝ :=
  if i ∈ D then 1 else if i ∈ W ∧ c i ∈ L then r else 0

lemma level_prob (D W : Finset I) (c : I → C) (L : Finset C)
    (hr : 0 ≤ r ∧ r ≤ 1) : ProbVec (level D W c L r) := by
  intro i
  unfold level
  split
  · exact ⟨zero_le_one,le_rfl⟩
  split
  · exact hr
  exact ⟨le_rfl,zero_le_one⟩

/-- The chord inequality for any two comparable bias vectors. -/
theorem chord [Fintype I] (hm : Full m) (hf : Submodular f)
    {x y t : I → ℝ} (hx : ProbVec x) (hy : ProbVec y) (ht : ProbVec t)
    (hxt : x ≤ t) (hty : t ≤ y) (hr : 0 ≤ r ∧ r ≤ 1)
    (he : ∀ i, t i = (1-r) * x i + r * y i) :
    (1-r)*draw m x f + r*draw m y f ≤ draw m t f := by
  have hl := (draw_tangent hm hf hx ht hxt).1
  have hu := (draw_tangent hm hf ht hy hty).2
  have ha : r * (∑ i, (y i - t i) * partialValue m f t i) =
      (1-r) * (∑ i, (t i - x i) * partialValue m f t i) := by
    rw [mul_sum,mul_sum]
    apply sum_congr rfl
    intro i _
    rw [he i]
    ring
  linarith only [mul_le_mul_of_nonneg_left hu hr.1,
    mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hr.2),ha]

theorem level_step [Fintype I] (hm : Full m) (hf : Submodular f)
    (D W : Finset I) (c : I → C) (L : Finset C) (k : C) (hk : k ∉ L)
    (hr : 0 ≤ r ∧ r ≤ 1) :
    (1-r) * draw m (level D W c L r) f +
      r * draw m (level (D ∪ W.filter (fun i => c i = k)) W c L r) f ≤
      draw m (level D W c (insert k L) r) f := by
  apply chord hm hf (level_prob _ _ _ _ hr) (level_prob _ _ _ _ hr)
    (level_prob _ _ _ _ hr) _ _ hr
  · intro i
    by_cases hd : i ∈ D
    · simp [level,hd]
    by_cases hw : i ∈ W
    · by_cases he : c i = k
      · simp [level,hd,hw,he,hk]
      by_cases hx : c i ∈ L <;> simp [level,hd,hw,he,hx]
      ring
    simp [level,hd,hw]
  · intro i
    by_cases he : c i = k
    · by_cases hd : i ∈ D <;> by_cases hw : i ∈ W <;> simp [level,hd,hw,he,hk,hr.1]
    simp [level,he]
  · intro i
    by_cases he : c i = k
    · by_cases hd : i ∈ D <;> by_cases hw : i ∈ W <;> simp [level,hd,hw,he,hk,hr.2]
    simp [level,he]

lemma detach_partial [Fintype I] (hl : l.Nodup) (hm : Full m)
    (hf : Submodular f) (D W : Finset I) (c : I → C) (hr : 0 ≤ r ∧ r ≤ 1) :
    draw l (fun _ => r) (payoff f D W c) ≤ draw m (level D W c l.toFinset r) f := by
  induction l generalizing D with
  | nil =>
    have he : level D W c ([] : List C).toFinset r = vertex D := by
      ext i
      simp [level,vertex]
    have hs : m.toFinset = univ := by ext i; simp [hm.2 i]
    rw [he,at_vertex,hs,univ_inter]
    simp [draw,payoff,sample]
  | cons k l ih =>
    obtain ⟨hk,hl'⟩ := List.nodup_cons.mp hl
    let B := W.filter (fun i => c i = k)
    have he : (fun O => payoff f D W c (insert k O)) = payoff f (D ∪ B) W c := by
      ext O
      rw [payoff,payoff,sample_add,sample_bit]
    rw [draw_cons,he,List.toFinset_cons]
    apply le_trans _ (level_step hm hf D W c l.toFinset k (by simpa using hk) hr)
    exact add_le_add (mul_le_mul_of_nonneg_left (ih hl' D) (sub_nonneg.mpr hr.2))
      (mul_le_mul_of_nonneg_left (ih hl' (D ∪ B)) hr.1)

/-- Detaching colors is valid even when a class contains a fixed element. -/
theorem detach_all [Fintype I] (hl : Full l) (hm : Full m)
    (hf : Submodular f) (D W : Finset I) (c : I → C) (hr : 0 ≤ r ∧ r ≤ 1) :
    draw l (fun _ => r) (payoff f D W c) ≤
      draw m (fun i => if i ∈ D then 1 else if i ∈ W then r else 0) f := by
  have he : level D W c l.toFinset r =
      fun i => if i ∈ D then 1 else if i ∈ W then r else 0 := by
    ext i
    simp [level,hl.2 (c i)]
  rw [← he]
  exact detach_partial hl.1 hm hf D W c hr

theorem detach [Fintype I] (hl : Full l) (hm : Full m)
    (hf : Submodular f) (D W : Finset I) (c : I → C) (_hd : Disjoint D W)
    (hr : 0 ≤ r ∧ r ≤ 1) :
    draw l (fun _ => r) (payoff f D W c) ≤
      draw m (fun i => if i ∈ D then 1 else if i ∈ W then r else 0) f :=
  detach_all hl hm hf D W c hr

end Tight.LocalBound
#print axioms Tight.LocalBound.chord
#print axioms Tight.LocalBound.detach_all
#print axioms Tight.LocalBound.detach
