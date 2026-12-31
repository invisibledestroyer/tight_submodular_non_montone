import DetRoundJoint
import Densities
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Logic.Encodable.Pi

/-! An exact common threshold sampler. This enumerates N^n outcomes.
It is used to prove the unconditional deterministic guarantee, without
claiming polynomial size for this particular construction. -/
namespace Tight.ThresholdLaw
open Finset Tight.Sampling
variable {n N : ℕ}

def weight (_o : Fin n → Fin N) : ℚ := ∏ _i : Fin n, (1/(N:ℚ))

def pickQ (x : Fin n → ℚ) (o : Fin n → Fin N) :=
  univ.filter fun i => ((o i).val:ℚ)/N < x i

lemma weight_nn (o : Fin n → Fin N) : 0 ≤ weight o := by
  unfold weight
  exact prod_nonneg fun _ _ => by positivity

lemma weight_total (hN : 0 < N) :
    ∑ o : Fin n → Fin N, weight o = 1 := by
  have hq : (N:ℚ) ≠ 0 := by positivity
  unfold weight
  rw [← Fintype.prod_sum (fun (_ : Fin n) (_ : Fin N) => (1/(N:ℚ)))]
  simp [hq]

lemma count_slots {k : ℕ} (hk : k ≤ N) :
    (univ.filter (fun j : Fin N => j.val < k)).card = k := by
  refine Eq.trans ?_ (Fintype.card_fin k)
  rw [← card_univ]
  apply card_bij (fun j hj => (⟨j.val,(mem_filter.mp hj).2⟩ : Fin k))
  · exact fun _ _ => mem_univ _
  · intro a _ b _ h
    exact Fin.ext (congrArg (@Fin.val k) h)
  · intro j _
    exact ⟨⟨j.val,j.isLt.trans_le hk⟩,mem_filter.mpr ⟨mem_univ _,j.isLt⟩,rfl⟩

noncomputable section

def pick (x : Fin n → ℝ) (o : Fin n → Fin N) :=
  univ.filter fun i => ((o i).val:ℝ)/N < x i

lemma pickQ_eq (x : Fin n → ℚ) (o : Fin n → Fin N) :
    pickQ x o = pick (fun i => (x i:ℝ)) o := by
  ext i
  simp only [pickQ,pick,mem_filter]
  exact and_congr_right fun _ => by
    rw [← Rat.cast_lt (K := ℝ),Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast]

lemma nested {x y : Fin n → ℝ} (o : Fin n → Fin N) (i : Fin n) (hi : x i ≤ y i) :
    i ∈ pick x o → i ∈ pick y o :=
  fun h => mem_filter.mpr ⟨mem_univ _,((mem_filter.mp h).2.trans_le hi)⟩

def Level (N : ℕ) (p : ℝ) := ∃ k : ℕ, k ≤ N ∧ p = (k:ℝ)/N

lemma prob_true (hN : 0 < N) {p : ℝ} (hp : Level N p) :
    (∑ j : Fin N, if (j.val:ℝ)/N < p then 1/(N:ℝ) else 0) = p := by
  obtain ⟨k,hk,rfl⟩ := hp
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  simp only [div_lt_div_iff_of_pos_right hn,Nat.cast_lt,← sum_filter,sum_const,
    count_slots hk,nsmul_eq_mul,mul_one_div]

lemma prob_event (hN : 0 < N) {p : ℝ} (hp : Level N p) (P : Prop) [Decidable P] :
    (∑ j : Fin N, if ((j.val:ℝ)/N < p ↔ P) then 1/(N:ℝ) else 0) =
      if P then p else 1-p := by
  by_cases he : P
  · simpa only [he,iff_true,if_true] using prob_true hN hp
  simp only [he,iff_false,if_false]
  have h (j : Fin N) :
      (if ¬ (j.val:ℝ)/N < p then 1/(N:ℝ) else 0) =
        1/(N:ℝ)-(if (j.val:ℝ)/N < p then 1/(N:ℝ) else 0) := by
    split <;> simp_all only [not_not,if_true,sub_self,sub_zero]
  simp_rw [h]
  rw [sum_sub_distrib,prob_true hN hp]
  simp [show (N:ℝ) ≠ 0 by positivity]

lemma atom (x : Fin n → ℝ) (o : Fin n → Fin N) (U : Finset (Fin n)) :
    (if pick x o = U then (weight o:ℝ) else 0) =
    ∏ i, (if (((o i).val:ℝ)/N < x i ↔ i ∈ U) then 1/(N:ℝ) else 0) := by
  have h : pick x o = U ↔ ∀ i, (((o i).val:ℝ)/N < x i ↔ i ∈ U) := by
    simp only [Finset.ext_iff,pick,mem_filter,mem_univ,true_and]
  split
  · rename_i he
    simp only [weight,Rat.cast_prod,Rat.cast_div,Rat.cast_one,Rat.cast_natCast,
      h.mp he,iff_self,if_true]
  rename_i he
  obtain ⟨i,hi⟩ := not_forall.mp (mt h.mpr he)
  exact (prod_eq_zero (mem_univ i) (if_neg hi)).symm

theorem law (hN : 0 < N) {x : Fin n → ℝ} (hx : ∀ i, Level N (x i)) :
    ProductLaw (fun o : Fin n → Fin N => (weight o:ℝ)) (pick x) (List.finRange n) x := by
  apply ProductLaw.of_masses _ (List.nodup_finRange _)
  intro U
  have hl : (List.finRange n).toFinset = univ := by ext; simp
  simp only [atom,mass,hl,subset_univ,if_true]
  rw [← Fintype.prod_sum (fun (i : Fin n) (j : Fin N) =>
    if ((j.val:ℝ)/N < x i ↔ i ∈ U) then 1/(N:ℝ) else 0)]
  exact prod_congr rfl fun i _ => prob_event hN (hx i) _

lemma mean (hN : 0 < N) {x : Fin n → ℝ} (hx : ∀ i, Level N (x i)) (i : Fin n) :
    Compare.marginal (fun o : Fin n → Fin N => (weight o:ℝ)) (pick x) i = x i := by
  have hl : Full (List.finRange n) := ⟨List.nodup_finRange _,fun j => List.mem_finRange j⟩
  let f : Finset (Fin n) → ℝ := fun U => if i ∈ U then 1 else 0
  have h := (law hN hx f).trans (product_law hl.1 f).symm
  simpa only [Compare.marginal,f,mul_ite,mul_one,mul_zero] using
    h.trans (by simpa only [Compare.marginal,f,mul_ite,mul_one,mul_zero] using
      marginal_mean hl x i)

lemma associated (hN : 0 < N) {x : Fin n → ℝ} (hx : ∀ i, Level N (x i)) (hz : ProbVec x) :
    DetRound.Associated (fun o : Fin n → Fin N => (weight o:ℝ)) (pick x) := by
  intro a b ha hb
  rw [law hN hx (fun S => a S * b S),law hN hx a,law hN hx b]
  exact DetRound.draw_harris hz a b ha hb

end
end Tight.ThresholdLaw
#print axioms Tight.ThresholdLaw.weight_total
#print axioms Tight.ThresholdLaw.law
