import GridChartJet

noncomputable section
namespace Tight.Lift
open scoped ContDiff
variable {d : ℕ} {F : X d → ℝ}

def linCoeff (k : Fin d) (x : X d) := (x k.succ).1 - (x k.succ).2
def slopeCoeff (k : Fin d) (i : Axis d) := linCoeff k (unitVec i)
def term (k : Fin d) (F : X d → ℝ) (x : X d) := linCoeff k x * F x

lemma linCoeff_box {p : ListQ d} {x : X d} (hx : box p x) (k : Fin d) :
    |linCoeff k x| ≤ 1 := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hx k.succ
  rw [if_neg k.succ_ne_zero] at h₄
  unfold linCoeff
  rw [abs_le]
  constructor <;> linarith only [h₁,h₂,h₃,h₄]

lemma slopeCoeff_bound (k : Fin d) (i : Axis d) : |slopeCoeff k i| ≤ 1 := by
  by_cases h : k.succ = i.1 <;> cases hb : i.2 <;>
    norm_num [slopeCoeff,linCoeff,unitVec,h,hb]

lemma slopeCoeff_zero (k : Fin d) {i : Axis d} (hi : i.1 = 0) : slopeCoeff k i = 0 := by
  simp [slopeCoeff,linCoeff,unitVec,hi]

lemma coeff_axis (k : Fin d) (x : X d) (i : Axis d) :
    HasDerivAt (fun t : ℝ => linCoeff k (x+t • unitVec i)) (slopeCoeff k i) 0 := by
  have he (t : ℝ) : linCoeff k (x+t • unitVec i) = linCoeff k x + t*slopeCoeff k i := by
    simp only [slopeCoeff,linCoeff,Pi.add_apply,Pi.smul_apply,Prod.fst_add,Prod.snd_add,
      Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring
  simp_rw [he]
  simpa only [one_mul] using
    (((hasDerivAt_id' (0:ℝ)).mul_const (slopeCoeff k i)).const_add (linCoeff k x))

lemma term_cd (hf : ContDiff ℝ ∞ F) (k : Fin d) : ContDiff ℝ ∞ (term k F) := by
  unfold term linCoeff
  fun_prop

lemma dir_term (hf : ContDiff ℝ ∞ F) (k : Fin d) (x : X d) (i : Axis d) :
    dir (term k F) i x = slopeCoeff k i * F x + linCoeff k x * dir F i x := by
  have h := (dir_axis (term_cd hf k) x i).unique ((coeff_axis k x i).mul (dir_axis hf x i))
  simpa only [zero_smul,add_zero] using h

lemma entry_term (hf : ContDiff ℝ ∞ F) (k : Fin d) (x : X d) (i j : Axis d) :
    entry (term k F) x i j = slopeCoeff k j * dir F i x +
      (slopeCoeff k i * dir F j x + linCoeff k x * entry F x i j) := by
  have h := entry_axis (term_cd hf k) x i j
  simp only [dir_term hf] at h
  have ha := ((dir_axis hf x i).const_mul (slopeCoeff k j)).add
    ((coeff_axis k x i).mul (entry_axis hf x i j))
  simpa only [zero_smul,add_zero] using h.unique ha

lemma dir_sum {ι : Type} [Fintype ι] {G : ι → X d → ℝ} (hg : ∀ k, ContDiff ℝ ∞ (G k))
    (x : X d) (i : Axis d) :
    dir (fun y => ∑ k, G k y) i x = ∑ k, dir (G k) i x := by
  have hs : ContDiff ℝ ∞ (fun y => ∑ k, G k y) := ContDiff.sum fun k _ => hg k
  apply (dir_axis hs x i).unique
  exact HasDerivAt.fun_sum (fun k _ => dir_axis (hg k) x i)

lemma entry_sum {ι : Type} [Fintype ι] {G : ι → X d → ℝ} (hg : ∀ k, ContDiff ℝ ∞ (G k))
    (x : X d) (i j : Axis d) :
    entry (fun y => ∑ k, G k y) x i j = ∑ k, entry (G k) x i j := by
  have hs : ContDiff ℝ ∞ (fun y => ∑ k, G k y) := ContDiff.sum fun k _ => hg k
  have h := entry_axis hs x i j
  simp only [dir_sum hg] at h
  exact h.unique (HasDerivAt.fun_sum (fun k _ => entry_axis (hg k) x i j))

end Tight.Lift
#print axioms Tight.Lift.entry_term
#print axioms Tight.Lift.entry_sum
