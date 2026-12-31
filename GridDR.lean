import GridPartial

/-! 比较两次张量积平均。不要求取两点时位于同一单元。 -/
noncomputable section
namespace Tight.FiniteLP.Mesh
open Function
variable {g : Mesh} {a b x z : g.Node} {t u : g.Space} {l : List g.Axis}

lemma mix_pair {r s A B C D : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (h1 : C ≤ A) (h2 : D ≤ A) (h3 : D ≤ B) (cross : r ≤ s ∨ C ≤ B) :
    mix s C D ≤ mix r A B := by
  rcases cross with h | h
  · unfold mix
    linarith only [mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hs'),
      mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr h), mul_le_mul_of_nonneg_left h3 hr]
  · have hA := mix_mono hs hs' h1 h2
    have hB := mix_mono hs hs' h h3
    rw [mix_same] at hA hB
    simpa only [mix_same] using mix_mono hr hr' hA hB

lemma base_mono (h : t ≤ u) : baseNode t ≤ baseNode u := by
  intro i
  exact Fin.le_def.mpr (min_le_min (Nat.floor_mono
    (mul_le_mul_of_nonneg_left (h i) g.mpos.le)) le_rfl)

lemma sweep_pair {F G : g.Node → ℝ} (ha : Cell a t) (hb : Cell b u) (hab : a ≤ b) (htu : t ≤ u)
    (hx : ∀ j, j ∉ l → x j ≤ z j)
    (he : ∀ v w : g.Node, v ≤ w → (∀ j, j ∉ l → v j = x j) →
      (∀ j, j ∉ l → w j = z j) → G w ≤ F v) :
    sweep b u G l z ≤ sweep a t F l x := by
  induction l generalizing x z with
  | nil => exact he x z (fun j => hx j (by simp)) (fun _ _ => rfl) (fun _ _ => rfl)
  | cons i l ih =>
    have go (r s : Fin (g.cap i + 1)) (hrs : r ≤ s) :
        sweep b u G l (update z i s) ≤ sweep a t F l (update x i r) := by
      apply ih
      · intro j hj
        by_cases ej : j = i
        · subst j; simpa using hrs
        rw [update_of_ne ej,update_of_ne ej]
        exact hx j (by simp [ej,hj])
      intro v w hv ev ew
      apply he v w hv
      · intro j hj
        simp only [List.mem_cons,not_or] at hj
        rw [ev j hj.2,update_of_ne hj.1]
      · intro j hj
        simp only [List.mem_cons,not_or] at hj
        rw [ew j hj.2,update_of_ne hj.1]
    rw [sweep,sweep]
    refine mix_pair (ha i).2.1 (ha i).2.2 (hb i).2.1 (hb i).2.2
      (go _ _ (hab i)) (go _ _ ((hab i).trans ((lt_step (hb i).1).le i))) (go _ _ ?_) ?_
    · apply Fin.le_def.mpr
      rw [step_at (ha i).1,step_at (hb i).1]
      exact Nat.succ_le_succ (Fin.le_def.mp (hab i))
    rcases (hab i).eq_or_lt with e | h
    · left
      unfold frac
      rw [e]
      exact sub_le_sub (mul_le_mul_of_nonneg_left (htu i) g.mpos.le) le_rfl
    · right
      apply go
      exact Fin.le_def.mpr (by rw [step_at (ha i).1]; exact Nat.succ_le_of_lt h)

lemma interp_antitone {F : g.Node → ℝ} (hf : Antitone F)
    {t u : g.Space} (ht : Inside t) (hu : Inside u) (h : t ≤ u) :
    interp F u ≤ interp F t :=
  sweep_pair ht.cell hu.cell (base_mono h) h (by simp [axes]) fun _ _ hv _ _ => hf hv

lemma partial_mono {F : g.Node → ℝ} (i : g.Axis) (ha : Cell a t) (hb : Cell b u)
    (hab : a ≤ b) (htu : t ≤ u)
    (hf : ∀ x z : g.Node, x ≤ z → g.edge z i →
      g.m * (F (g.step z i) - F z) ≤ g.m * (F (g.step x i) - F x)) :
    partialCell b u F i ≤ partialCell a t F i := by
  unfold partialCell
  apply sweep_pair ha hb hab htu
  · intro j hj
    have e := axis_rest hj
    subst j
    simpa using hab i
  intro v w hv _ ew
  apply hf v w hv
  unfold edge
  rw [ew i (axis_out i),update_self]
  exact (hb i).1

namespace Feas
variable {y : g.Var → ℝ} (h : g.Feas y)
include h

lemma interp_D (ht : Inside t) (hu : Inside u) (htu : t ≤ u) :
    interp (fun v => ev (g.D v) y) u ≤ interp (fun v => ev (g.D v) y) t :=
  interp_antitone (fun _ _ hv => h.decrease hv) ht hu htu

lemma interp_DR (k : Bool) (i : g.Axis) (ht : Inside t) (hu : Inside u) (htu : t ≤ u) :
    partialCell (baseNode u) u (fun v => ev (g.U k v) y) i ≤
      partialCell (baseNode t) t (fun v => ev (g.U k v) y) i := by
  apply partial_mono i ht.cell hu.cell (base_mono htu) htu
  intro v w hv he
  rw [← ev_slope,← ev_slope]
  exact h.dr k hv he

lemma interp_D_nonneg (ht : Inside t) : 0 ≤ interp (fun v => ev (g.D v) y) t :=
  interp_nonneg ht h.diff_nonneg

lemma interp_U_nonneg (k : Bool) (ht : Inside t) : 0 ≤ interp (fun v => ev (g.U k v) y) t :=
  interp_nonneg ht (h.nonneg k)

lemma interp_diff_bound {v : g.Diag} (hv : 0 < (v.val none).val)
    (ht : Inside t) (hvt : loc v.val ≤ t) :
    interp (fun w => ev (g.D w) y) t ≤ g.m * ev (g.U false v.val) y / (v.val none).val := by
  have hh := h.interp_D (loc_inside v.val) ht hvt
  rw [interp_node] at hh
  exact hh.trans (h.diff_bound hv le_rfl)

end Feas
end Tight.FiniteLP.Mesh

#print axioms Tight.FiniteLP.Mesh.Feas.interp_DR
#print axioms Tight.FiniteLP.Mesh.Feas.interp_diff_bound
