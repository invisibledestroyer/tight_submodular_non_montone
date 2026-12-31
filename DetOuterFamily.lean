import DetOuterBound
import RandomFamily

namespace Tight.Exec.Prog
variable {I R α : Type} {t : Prog I R α} {E : Env I R} {w : Rate}
    {b : ℕ} {Q : α → Prop}

/-- Evaluation uses only the actual replies. The coin case is empty. -/
def pureRun (E : Env I R) : (t : Prog I R α) → t.Pure → α
  | .done a, _ => a
  | .check U k, h => pureRun E (k (E.test U)) (h _)
  | .read U k, h => pureRun E (k (E.value U)) (h _)
  | .toss _ _, h => h.elim

lemma Safe.pureRun (h : t.Safe E w b Q) (hp : t.Pure) : Q (t.pureRun E hp) := by
  induction t generalizing b with
  | done => exact h
  | read U k ih | check U k ih =>
    rw [Safe] at h
    rw [Prog.pureRun]
    exact ih _ h.2 _
  | toss => contradiction

lemma pure_mean (hp : t.Pure) (f : α → ℝ) :
    t.mean E f = f (t.pureRun E hp) := by
  induction t with
  | done => rfl
  | read U k ih | check U k ih =>
    rw [mean,pureRun]
    exact ih _ _
  | toss => contradiction

end Tight.Exec.Prog

noncomputable section
namespace Tight.Exec.DetOuter
open Tight.Match Tight.Greedy Tight.FiniteLP Tight.Certificate

/-- Determinism and uniform polynomial bounds are imposed on the actual
oracle programs. This class makes no bound on local arithmetic. -/
def Certified (t : Policy) : Prop :=
  (∀ n, (t n).Pure) ∧ ∀ w, ∃ b, Major b ∧
    ∀ n (M : Mat n) E, Instance M E → (t n).Safe E w (b n) M.ind

def family : Family := {a | ∃ t, Certified t ∧ a = profile t}

theorem family_poly : ratios family ⊆ Hardness.poly := by
  rintro c ⟨a,⟨t,h,rfl⟩,hc⟩
  obtain ⟨d,_,hd⟩ := h.2 coinRate
  obtain ⟨b,⟨q,hq⟩,hb⟩ := h.2 valueRate
  apply policy_poly hc b d (q.map (Nat.castRingHom ℝ)) (fun n => (h.1 n).fair) hd hb
  intro n _
  rw [Polynomial.eval_map,Polynomial.eval₂_at_natCast]
  change (b n : ℝ) ≤ ((q.eval n : ℕ) : ℝ)
  exact Nat.cast_le.mpr (hq n)

def finish (p : Code ℝ) (d : Limits) (η : ℚ) : Policy :=
  fun n => run realLE (p n) d η

variable {d : Limits} {p : Code ℝ} {η : ℚ} {α : ℝ}
  (h : Spec d α p) (he : 0 < η) (ha : α ≤ 1)

include h he ha in
theorem certified : Certified (finish p d η) := by
  refine ⟨fun n => run_pure realLE (h.pure n) d η,
    fun w => ⟨cost d η w,major_cost η w (h.major w),?_⟩⟩
  intro n M E hi
  obtain ⟨O,ho,hopt⟩ := maximizer M E.value
  exact (run_safe h.toCorrect he realLE_iff hi ho hopt ha w).mono le_rfl (fun _ hI => hI.1)

include h he ha in
theorem achieve {c : ℝ} (hc : c ≤ max 0 (α-(η:ℝ))) : c ∈ ratios family := by
  have ht := certified h he ha
  refine ⟨profile (finish p d η),⟨_,ht,rfl⟩,?_⟩
  rintro V u ⟨n,M,E,O,hi,ho,hopt,hpair⟩
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj hpair
  rw [Prog.pure_mean (ht.1 n)]
  have hs := (run_safe h.toCorrect he realLE_iff hi ho hopt ha valueRate).pureRun (ht.1 n)
  apply (mul_le_mul_of_nonneg_right hc (hi.nn O)).trans
  rw [max_mul_of_nonneg _ _ (hi.nn O),zero_mul]
  exact max_le (hi.nn _) hs.2

/-- This is the remaining inner construction obligation. It quantifies
over finite valid pass descriptions, independently of the ground size. -/
def ImplementsPasses : Prop :=
  ∀ (η : ℚ) (gs : List Mesh), LowerValid η gs →
    ∃ d p α, Spec d α p ∧ α ≤ 1 ∧ (FiniteLP.floor gs:ℝ)-7*η ≤ α

theorem at_lower (hh : ImplementsPasses) {gs : List Mesh} (hg : LowerValid η gs)
    {c : ℝ} (hc : c ≤ (lowerValue η gs:ℝ)) : c ∈ ratios family := by
  obtain ⟨d,p,a,hs,hu,hl⟩ := hh _ _ hg
  apply achieve hs hg.1 hu
  apply hc.trans
  rw [lowerValue,Rat.cast_max,Rat.cast_zero,Rat.cast_sub,Rat.cast_mul,Rat.cast_ofNat]
  exact max_le_max le_rfl (by linarith only [hl])

theorem attain (hh : ImplementsPasses) (ε : ℝ) (he : 0 < ε) :
    C-ε ∈ ratios family := by
  obtain ⟨a,gs,ha,hc⟩ := near_description he
  exact at_lower hh (decode_sound ha) hc.le

theorem common (hh : ImplementsPasses) :
    IsLUB (ratios family) C ∧ IsLUB Hardness.poly C :=
  ⟨Match.limit (attain hh) family_poly Tight.flatten_all,Final.rand_common.2⟩

end Tight.Exec.DetOuter
#print axioms Tight.Exec.Prog.pure_mean
#print axioms Tight.Exec.DetOuter.family_poly
#print axioms Tight.Exec.DetOuter.achieve
#print axioms Tight.Exec.DetOuter.common
