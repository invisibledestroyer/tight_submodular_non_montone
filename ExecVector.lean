import ExecGather
import ExecProbeCost

namespace Tight.FiniteLP.LowerValid
open Tight.Exec Tight.Sampling Finset
variable {I R : Type} [DecidableEq I] {η : ℚ} {gs : List Mesh} (h : LowerValid η gs)
  (u : Point I) (l : List I)

section Program
variable [Zero R] [Add R] [Sub R] [SMul ℚ R]

def coordinate (e : I) : Prog I R R := Prog.scale (1/(gs.length:ℚ))
  (Prog.sumAll (fun j => (h.pass j).probe u l e))

def sampleDir : Prog I R (I → R) := Prog.gather (h.coordinate u l) l

end Program

/-- A fixed scheme-dependent scale. Using a sum simplifies the uniform cost estimate. -/
def scaleQ : ℚ := 1 + ∑ j, (h.pass j).g.B
def unitCost (w : Rate) (n : ℕ) := gs.length * ∑ j, (h.pass j).probeCost w n

lemma scale_pos : 0 < h.scaleQ :=
  add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg fun j _ => (h.pass j).g.B_pos.le)

variable (E : Env I ℝ)
lemma coordinate_mean [Fintype I] (hl : Full l) (e : I) :
    (h.coordinate u l e).mean E id = h.direction u l E.value e := by
  simp only [coordinate,Prog.mean_scale,Prog.mean_sumAll,direction,Rat.cast_div,Rat.cast_one,
    Rat.cast_natCast]
  rw [mul_comm,← div_eq_mul_one_div]
  simp only [Stage.probe_mean _ _ _ _ _ hl]

lemma sampled_pairing [Fintype I] (hl : Full l) (w : I → ℝ) :
    (h.sampleDir u l).mean E (fun y => ∑ i, y i * w i) =
      ∑ i, h.direction u l E.value i * w i := by
  simp only [sampleDir,Prog.gather_pairing hl,h.coordinate_mean u l E hl]

variable (w : Rate) {B : ℝ} (hb : ∀ U, 0 ≤ E.value U ∧ E.value U ≤ B)
include hb
set_option maxHeartbeats 650000 in
lemma coordinate_safe (e : I) : (h.coordinate u l e).Safe E w (h.unitCost w l.length)
    (fun a => |a| ≤ (h.scaleQ:ℝ) * B) := by
  let c := ∑ j, (h.pass j).probeCost w l.length
  have hc (j) : (h.pass j).probeCost w l.length ≤ c := by
    exact single_le_sum (f := fun j => (h.pass j).probeCost w l.length)
      (fun i _ => Nat.zero_le ((h.pass i).probeCost w l.length)) (mem_univ j)
  have hs (j) : ((h.pass j).probe u l e).Safe E w c (fun a => |a| ≤ ((h.pass j).g.B:ℝ)*B) :=
    ((h.pass j).probe_safe u l e E w hb).mono (hc j) (fun _ a => a)
  have hv := Prog.safe_scale (1/(gs.length:ℚ)) (Prog.safe_sumAll hs)
  rw [Fintype.card_fin] at hv
  apply hv.mono le_rfl
  intro a ha
  have hp : (1:ℝ) ≤ gs.length := by
    have hh : 0 < gs.length := by exact_mod_cast h.num_pos
    exact_mod_cast (show 1 ≤ gs.length from hh)
  have hd : |((1/(gs.length:ℚ) : ℚ):ℝ)| ≤ 1 := by
    rw [Rat.cast_div,Rat.cast_one,Rat.cast_natCast,abs_of_nonneg (by positivity)]
    exact (div_le_one h.num_pos).mpr hp
  have hB := (hb ∅).1.trans (hb ∅).2
  rw [← sum_mul,← mul_assoc] at ha
  apply ha.trans
  apply mul_le_mul_of_nonneg_right _ hB
  refine (mul_le_of_le_one_left (sum_nonneg (fun j _ => ?_)) hd).trans ?_
  · exact_mod_cast (h.pass j).g.B_pos.le
  simp [scaleQ]

theorem sampleDir_safe : (h.sampleDir u l).Safe E w (l.length * h.unitCost w l.length)
    (fun y => ∀ i, |y i| ≤ (h.scaleQ:ℝ)*B) :=
  Prog.gather_safe (mul_nonneg (by exact_mod_cast h.scale_pos.le) ((hb ∅).1.trans (hb ∅).2))
    (h.coordinate_safe u l E w hb) l

end Tight.FiniteLP.LowerValid
#print axioms Tight.FiniteLP.LowerValid.sampled_pairing
#print axioms Tight.FiniteLP.LowerValid.sampleDir_safe
