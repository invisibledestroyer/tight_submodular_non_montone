import ProductPass
import PassBuild

noncomputable section
namespace Tight.FiniteLP.LowerValid
open Tight.Sampling Tight.Compare Finset
variable {η : ℚ} {gs : List Mesh} (h : LowerValid η gs)

def pass (j : Fin gs.length) : Stage := Stage.atIndex h.2.2.2 j

include h in
lemma many : 1 ≤ (η:ℝ) * (Fintype.card (Fin gs.length):ℝ) := by
  rw [Fintype.card_fin,h.2.2.1]
  exact Grid.rounds_spec (by exact_mod_cast h.1)

include h in
lemma num_pos : 0 < (gs.length:ℝ) := by
  have hh := h.many
  rw [Fintype.card_fin] at hh
  by_contra! h'
  linarith only [hh,mul_nonpos_of_nonneg_of_nonpos (show (0:ℝ) ≤ η by exact_mod_cast h.1.le) h']

variable {I : Type} [DecidableEq I] [Fintype I] (u : Point I) (l : List I)
  (f : Finset I → ℝ)

def direction (e : I) : ℝ :=
  (∑ j : Fin gs.length, (h.pass j).meanDir u l f e) / gs.length

lemma kept (j : Fin gs.length) (O : Finset I) :
    (h.pass j).retained u O = O \ omitted η initial gs u.x j := by
  ext e
  simp only [pass,Stage.retained,mem_filter,mem_sdiff,Stage.skipped_iff]

/-- Equation (7.1), stated for a specific maximizing candidate. -/
theorem average (O : Finset I) (hl : Full l) (hf : Submodular f) (hn : ∀ U, 0 ≤ f U)
    (hb : u.Bounded l f (f O)) :
    ∃ j : Fin gs.length, ∃ X : (h.pass j).g.Diag, (h.pass j).g.candidate X ∧
      ((floor gs:ℝ)-3*η)*f O ≤ draw l ((h.pass j).base u X) f +
        ∑ i, h.direction u l f i * (vertex O i - u.real i) := by
  let r := fun j => (h.pass j).reward u l f
  let p := fun j => ∑ i, (h.pass j).meanDir u l f i * (vertex O i-u.real i)
  have hn' : 0 < gs.length := by exact_mod_cast h.num_pos
  have hu : (univ : Finset (Fin gs.length)).Nonempty := ⟨⟨0,hn'⟩,mem_univ _⟩
  obtain ⟨k,_,hk⟩ := exists_max_image univ r hu
  obtain ⟨X,hc,he⟩ := (h.pass k).reward_mem u l f
  refine ⟨k,X,hc,?_⟩
  rw [← he]
  apply Randomized.bound (ι := Fin gs.length)
  refine ⟨fun j => ((h.pass j).g.alpha:ℝ),fun j => f ((h.pass j).retained u O),r,p,
    by exact_mod_cast h.1.le,?_,by exact_mod_cast (floor_mem gs).1,
    by exact_mod_cast (floor_mem gs).2,hn _,fun j => (good_at h.2.2.2 j).2,fun _ => hn _,
    by rw [Fintype.card_fin]; exact h.num_pos,h.many,?_,?_,?_,?_⟩
  · exact_mod_cast (show 4*η ≤ 1 by linarith only [h.2.1])
  · simp only [h.kept u]
    exact omission_loss h.2.2.2 u.x O hf hn
  · simpa only [sum_const,card_univ,nsmul_eq_mul] using
      (sum_le_sum (s := univ) (fun i hi => hk i hi))
  · unfold p direction
    rw [sum_comm,mul_sum,Fintype.card_fin]
    apply sum_congr rfl
    intro i _
    rw [← sum_mul,← mul_assoc,mul_div_cancel₀ _ h.num_pos.ne']
  intro j
  exact (h.pass j).randomized u l f O hl hf hn (hn O) hb

end Tight.FiniteLP.LowerValid
#print axioms Tight.FiniteLP.LowerValid.average
