import WalkPack
import Mathlib.Data.Fintype.BigOperators

namespace Tight.GridRound
open Finset Tight.Packing
variable {I : Type} [DecidableEq I] [Fintype I]

/-- The saturated original coordinates are independent even before all
other coordinates have become integral. -/
theorem independent_end {P : Finset I → Prop} {test : Finset I → Bool} {q : ℕ}
    {z : Option I → ℕ} (M : Packing.Independent P) (ht : ∀ U, test U = true ↔ P U)
    (hq : 0 < q) (hz : Feasible (capacity q test) z) :
    P (univ.filter fun i => z (some i) = q) := by
  let A := univ.filter fun i => z (some i) = q
  have he : (∑ i ∈ A, z (some i)) = q*A.card := by
    rw [sum_congr rfl (show ∀ i ∈ A, z (some i) = q from fun _ hi =>
      (mem_filter.mp hi).2),sum_const,smul_eq_mul,mul_comm]
  have hc := (feasible_iff.mp hz).2 A
  rw [he] at hc
  have hr := Nat.le_of_mul_le_mul_left hc hq
  have hn : (A.powerset.filter (fun B => test B)).Nonempty :=
    ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),(ht _).mpr M.empty⟩⟩
  obtain ⟨B,hb,hh⟩ := exists_mem_eq_sup _ hn card
  obtain ⟨hs,hp⟩ := mem_filter.mp hb
  have hba : B = A := eq_of_subset_of_card_le (mem_powerset.mp hs) (hr.trans_eq hh)
  change P A
  rw [← hba]
  exact (ht _).mp hp

def gridStart (q : ℕ) (p : I → ℚ) : Option I → ℕ
  | some i => ⌊(q:ℚ)*p i⌋₊
  | none => q*Fintype.card I - ∑ i, ⌊(q:ℚ)*p i⌋₊

lemma floor_exact {q : ℕ} {p : ℚ} (hp : 0 ≤ p) (hd : p.den ∣ q) :
    (⌊(q:ℚ)*p⌋₊:ℚ) = q*p := by
  obtain ⟨r,hr⟩ := hd
  have hd' : (p.den:ℝ) ≠ 0 := (Nat.cast_pos.mpr p.den_pos).ne'
  have hn : 0 ≤ (p.num:ℝ) := by exact_mod_cast (Rat.num_nonneg.mpr hp)
  have he : (q:ℝ)*(p:ℝ) = ((r*p.num.natAbs:ℕ):ℝ) := by
    rw [hr,Nat.cast_mul,Nat.cast_mul,Nat.cast_natAbs,Int.cast_abs,abs_of_nonneg hn,
      Rat.cast_def]
    field_simp
  have he' : (q:ℚ)*p = ((r*p.num.natAbs:ℕ):ℚ) := by exact_mod_cast he
  rw [he',Nat.floor_natCast]

omit [DecidableEq I] in
theorem gridStart_rate {p : I → ℚ} {q : ℕ} (hq : 0 < q)
    (hp : ∀ i, 0 ≤ p i) (hd : ∀ i, (p i).den ∣ q) (i : I) :
    (gridStart q p (some i):ℚ) / q = p i := by
  rw [gridStart,floor_exact (hp i) (hd i),mul_div_cancel_left₀ _ (by positivity)]

theorem gridStart_ok {p : I → ℚ} {q : ℕ} {test : Finset I → Bool}
    (hp : ∀ i, 0 ≤ p i) (hd : ∀ i, (p i).den ∣ q)
    (hr : ∀ A : Finset I, (∑ i ∈ A, p i) ≤ Packing.rank test A) :
    Feasible (capacity q test) (gridStart q p) ∧
    TightAt (capacity q test) (gridStart q p) univ := by
  have hf : RealCaps q test (gridStart q p) := by
    intro A
    apply (Nat.cast_le (α := ℚ)).mp
    rw [Nat.cast_sum,Nat.cast_mul]
    simp only [gridStart,floor_exact (hp _) (hd _),← mul_sum]
    exact mul_le_mul_of_nonneg_left (hr A) (Nat.cast_nonneg _)
  have ht : ∑ i, gridStart q p i = q * Fintype.card I := by
    have hl := sum_le_sum (s := univ) (fun i _ => realCaps_le hf i)
    rw [sum_const,card_univ,smul_eq_mul,mul_comm] at hl
    rw [Fintype.sum_option]
    exact Nat.sub_add_cancel hl
  exact ⟨feasible_iff.mpr ⟨ht.le,hf⟩,by simpa [TightAt,capacity] using ht⟩

end Tight.GridRound
#print axioms Tight.GridRound.independent_end
#print axioms Tight.GridRound.gridStart_ok
#print axioms Tight.GridRound.gridStart_rate
