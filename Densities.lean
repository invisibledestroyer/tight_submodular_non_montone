import Certificate
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! Realize all rational densities on a single cyclic group. -/
namespace Tight.Certificate
open Blocks Finset

theorem count_of_ratio (q : ℚ) (h0 : 0 < q) (h1 : q < 1)
    {D : ℕ} (hD : 0 < D) (hd : q.den ∣ D) :
    ∃ k : ℕ, 0 < k ∧ k < D ∧ (k:ℝ) / D = (q:ℝ) := by
  obtain ⟨r,hr⟩ := hd
  have hq : 0 < (q:ℝ) := by exact_mod_cast h0
  have hq1 : (q:ℝ) < 1 := by exact_mod_cast h1
  have hD' : 0 < (D:ℝ) := by positivity
  have hd' : 0 < (q.den:ℝ) := Nat.cast_pos.mpr q.den_pos
  have eq : (q:ℝ) = (q.num:ℝ) / (q.den:ℝ) := by rw [Rat.cast_def]
  have hn : 0 < (q.num:ℝ) := (div_pos_iff_of_pos_right hd').mp (eq ▸ hq)
  let k := q.num.natAbs * r
  have hk : (k:ℝ) / D = (q:ℝ) := by
    apply (div_eq_iff hD'.ne').mpr
    unfold k
    rw [Nat.cast_mul,Nat.cast_natAbs,Int.cast_abs,abs_of_pos hn,hr,Nat.cast_mul,eq,
      ← mul_assoc,div_mul_cancel₀ _ hd'.ne']
  rw [← hk] at hq hq1
  exact ⟨k,Nat.cast_pos.mp ((div_pos_iff_of_pos_right hD').mp hq),
    Nat.cast_lt.mp ((div_lt_one hD').mp hq1),hk⟩

theorem common_group {I : Type} [Fintype I] [DecidableEq I] (F : Strict I) :
    ∃ (S : Type) (_ : Fintype S) (_ : AddGroup S) (_ : DecidableEq S)
      (H : I → Finset S), (∀ j, (H j).Nonempty) ∧ (∀ j, ((H j)ᶜ).Nonempty) ∧
      ∀ i, density (H i) = (F.q i:ℝ) := by
  let D := ∏ i, (F.q i).den
  have hD : 0 < D := prod_pos (fun i _ => (F.q i).den_pos)
  letI : NeZero D := ⟨hD.ne'⟩
  have he (i : I) := count_of_ratio _ (F.density i).1 (F.density i).2 hD
    (dvd_prod_of_mem (fun j => (F.q j).den) (mem_univ i))
  choose k hk using he
  have hsub (i : I) : k i ≤ (univ : Finset (Fin D)).card := by
    simpa using (hk i).2.1.le
  choose H _ hH using fun i => exists_subset_card_eq (hsub i)
  refine ⟨Fin D,inferInstance,inferInstance,inferInstance,H,
    fun j => card_pos.mp (by rw [hH]; exact (hk j).1),?_,?_⟩
  · intro j
    rw [← card_pos,card_compl,Fintype.card_fin,hH]
    exact Nat.sub_pos_of_lt (hk j).2.1
  · intro i
    rw [density,Fintype.card_fin,hH]
    exact (hk i).2.2

end Tight.Certificate
