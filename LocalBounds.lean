import Prefix

/-! The pointwise estimates in §6.4, using fixed dense and color outcomes. -/
noncomputable section
namespace Tight.LocalBound
open Finset Compare
variable {I C : Type*} [DecidableEq I] {f : Finset I → ℝ}

def after (W Z : Finset I) (z : I) := if z ∈ W then Z.erase z else Z
def loss (f : Finset I → ℝ) (W Z : Finset I) (z : I) := f Z - f (after W Z z)
def gain (f : Finset I → ℝ) (Z : Finset I) (i : I) := f (insert i Z) - f Z

lemma loss_zero (W Z : Finset I) (z : I) (hz : z ∉ W) :
    loss f W Z z = 0 := by simp [loss,after,hz]

lemma loss_in (W Z : Finset I) (z : I) (hz : z ∈ W) :
    loss f W Z z = f Z - f (Z \ {z}) := by
  have he : Z \ {z} = Z.erase z := by
    ext i
    simp [and_comm]
  simp [loss,after,hz,he]

theorem losses (hf : Submodular f) (hn : ∀ U, 0 ≤ f U) (W Z S : Finset I) :
    (∑ z ∈ W, max (loss f W Z z) 0) ≤ f Z ∧
    (∑ i ∈ S, max (-(gain f Z i)) 0) ≤ f Z := by
  obtain ⟨h₁,h₂⟩ := local_losses hf hn Z W S
  refine ⟨le_trans (le_of_eq (sum_congr rfl ?_)) h₁,?_⟩
  · intro i hi
    rw [loss_in W Z i hi]
  · simpa only [gain,neg_sub] using h₂

/-- Includes a move that reinserts the deleted element with a different color. -/
theorem gain_after (hf : Submodular f) (W Z : Finset I) (i z : I) :
    gain f Z i - max (-(loss f W Z z)) 0 ≤ gain f (after W Z z) i := by
  by_cases hz : z ∈ W
  · by_cases hi : i = z
    · subst i
      have h := le_max_left (-(loss f W Z z)) (0:ℝ)
      have he : insert z (Z.erase z) = insert z Z := by
        ext j
        simp only [mem_insert,mem_erase]
        tauto
      simp only [gain,loss,after,if_pos hz,he] at h ⊢
      linarith
    have hu : insert i (Z.erase z) ∪ Z = insert i Z := by
      ext j
      simp only [mem_union,mem_insert,mem_erase]
      tauto
    have ht : insert i (Z.erase z) ∩ Z = Z.erase z := by
      ext j
      by_cases h : j = i
      · simp [h,hi]
      simp [h]
    have hb := hf (insert i (Z.erase z)) Z
    rw [hu,ht] at hb
    apply le_trans (sub_le_self _ (le_max_right _ _))
    simp only [gain,after,if_pos hz]
    linarith
  simp [gain,loss,after,hz]

variable [DecidableEq C]

def sample (D W : Finset I) (c : I → C) (O : Finset C) :=
  D ∪ W.filter (fun i => c i ∈ O)

lemma sample_erase (D W : Finset I) (c : I → C) (O : Finset C)
    (hd : Disjoint W D) (z : I) :
    sample D (W.erase z) c O = after W (sample D W c O) z := by
  by_cases hz : z ∈ W
  · have hzd := disjoint_left.mp hd hz
    ext i
    by_cases hi : i = z
    · simp [sample,after,hi,hz,hzd]
    simp [sample,after,hz,hi]
  simp [after,hz]

lemma sample_insert (D A : Finset I) (c : I → C) (O : Finset C)
    (i : I) (k : C) (hi : i ∉ A) :
    sample D (insert i A) (Function.update c i k) O =
      if k ∈ O then insert i (sample D A c O) else sample D A c O := by
  ext j
  by_cases hj : j = i
  · split <;> simp_all [sample]
  split <;> simp [sample,hj,Function.update_of_ne]

lemma close (D W : Finset I) (c : I → C) (O : Finset C)
    (hd : Disjoint W D) (k : C) :
    sample D W c O \ W.filter (fun i => c i = k) = sample D W c (O.erase k) := by
  ext i
  by_cases hi : i ∈ W
  · simp [sample,hi,disjoint_left.mp hd hi,and_comm]
  simp [sample,hi]

theorem close_sum [Fintype C] (hf : Submodular f) (D W : Finset I)
    (c : I → C) (O : Finset C) (hd : Disjoint W D) :
    (∑ z ∈ W, loss f W (sample D W c O) z) ≤
      ∑ k : C, (f (sample D W c O) - f (sample D W c (O.erase k))) := by
  rw [← sum_fiberwise_of_maps_to (fun i _ => mem_univ (c i))]
  apply sum_le_sum
  intro k _
  rw [← close D W c O hd k]
  refine le_trans (le_of_eq (sum_congr rfl ?_)) (deletion_gains hf _ _)
  intro z hz
  exact loss_in W _ z (mem_filter.mp hz).1

def fraction [Fintype C] (O : Finset C) : ℝ := (O.card:ℝ) / Fintype.card C

/-- At fixed outcomes the sum over destination colors. -/
theorem move_sum [Fintype C] (f : Finset I → ℝ) (D W : Finset I) (c : I → C)
    (O : Finset C) (hd : Disjoint W D) (i z : I) (hi : i ∉ W.erase z) :
    (∑ k : C, (f (sample D (insert i (W.erase z)) (Function.update c i k) O) -
      f (sample D W c O))) =
      Fintype.card C * (-loss f W (sample D W c O) z) +
      (O.card:ℝ) * gain f (after W (sample D W c O) z) i := by
  let Z := sample D W c O
  have hs (k : C) : f (sample D (insert i (W.erase z)) (Function.update c i k) O) -
      f Z = -loss f W Z z + if k ∈ O then gain f (after W Z z) i else 0 := by
    rw [sample_insert D _ _ _ _ _ hi,sample_erase D _ _ _ hd]
    split <;> simp only [loss,gain,Z] <;> ring
  unfold Z at hs
  simp_rw [hs]
  rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter]
  simp only [sum_const,card_univ,nsmul_eq_mul]

theorem move_avg [Fintype C] [Nonempty C] (f : Finset I → ℝ) (D W : Finset I)
    (c : I → C) (O : Finset C) (hd : Disjoint W D) (i z : I) (hi : i ∉ W.erase z) :
    (∑ k : C, (f (sample D (insert i (W.erase z)) (Function.update c i k) O) -
      f (sample D W c O))) / Fintype.card C =
      -loss f W (sample D W c O) z +
      fraction O * gain f (after W (sample D W c O) z) i := by
  have hc : (Fintype.card C:ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  rw [move_sum _ _ _ _ _ hd _ _ hi,add_div,mul_div_cancel_left₀ _ hc]
  simp only [fraction,div_mul_eq_mul_div]

end Tight.LocalBound
#print axioms Tight.LocalBound.losses
#print axioms Tight.LocalBound.gain_after
#print axioms Tight.LocalBound.close_sum
#print axioms Tight.LocalBound.move_avg
