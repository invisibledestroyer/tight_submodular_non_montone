import FairCodeVector
import FairSave

/-! An integer score with a single uniform half-step threshold.
The event is increasing both in the vector and in the threshold index.
Reversing that index and negating the vector exchanges the two bits. -/
namespace Tight.Fair
open Finset Exec
variable {n r m H : ℕ}
abbrev Axis (r m : ℕ) := Fin r × Fin m

def inner (c : CodeWord r m) (v : Axis r m → ℤ) : ℤ := ∑ j, v (j,c j)

def threshold (c : Fin n → CodeWord r m) (H : ℕ) (v : Axis r m → ℤ)
    (t : Fin (2*H)) : Finset (Fin n) :=
  univ.filter (fun i => (H:ℤ) ≤ inner (c i) v + t.val)

lemma threshold_mono (c : Fin n → CodeWord r m) (H : ℕ) :
    Monotone (fun z : (Axis r m → ℤ) × Fin (2*H) => threshold c H z.1 z.2) := by
  intro a b h i hi
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2.trans
    (add_le_add (sum_le_sum fun _ _ => h.1 _) (Int.ofNat_le.mpr h.2))⟩

lemma threshold_flip (c : Fin n → CodeWord r m) (H : ℕ)
    (v : Axis r m → ℤ) (t : Fin (2*H)) :
    threshold c H (-v) t.rev = (threshold c H v t)ᶜ := by
  have ht : t.val < 2*H := t.isLt
  ext i
  simp only [threshold,mem_filter,mem_univ,true_and,mem_compl,inner,Pi.neg_apply,
    sum_neg_distrib,Fin.val_rev]
  omega

lemma major_length (d : ℕ) : Major (codeLen d) :=
  (major_codeLen d 2).le (fun _ => (Nat.lt_two_pow_self).le)

theorem major_threshold (d L K : ℕ) (H : ℕ → ℕ)
    (hk : ∀ n, H n ≤ K * codeLen d n) :
    Major (fun n => Fintype.card (Small (CodeAxis d n) (Fin (2*H n)) L)) := by
  apply small_major _ (major_codeAxis d)
  simp only [Fintype.card_fin]
  exact (Major.const 2).mul (((Major.const K).mul (major_length d)).le hk)

end Tight.Fair
#print axioms Tight.Fair.threshold_flip
#print axioms Tight.Fair.major_threshold
