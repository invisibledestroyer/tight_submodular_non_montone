import CertBalance

noncomputable section
namespace Tight.Search
open Certificate Hardness Repair Set

variable {I K : Type} (e : I ≃ K)

def pull (x : Pair K) : Pair I := (fun i => x.1 (e i),fun i => x.2 (e i))

lemma pull_poly {f : Pair I → ℝ} (hf : RatPoly f) : RatPoly (f ∘ pull e) := by
  induction hf with
  | rational r => exact .rational r
  | left i => exact .left (e i)
  | right i => exact .right (e i)
  | add _ _ a b => exact .add a b
  | sub _ _ a b => exact .sub a b
  | mul _ _ a b => exact .mul a b

variable [DecidableEq I] [DecidableEq K]

def pullIndex := Sum.map e.symm e.symm

lemma pull_axis (j : K ⊕ K) (x : Pair K) (t : ℝ) :
    pull e (x+t • axis j) = pull e x + t • axis (pullIndex e j) := by
  cases j <;> ext i <;> simp [pull,axis,pullIndex,Equiv.eq_symm_apply]

lemma partial_pull (f : Pair I → ℝ) (j : K ⊕ K) :
    partialAt (f ∘ pull e) j = partialAt f (pullIndex e j) ∘ pull e := by
  funext x
  simp only [Function.comp_def,partialAt,pull_axis]

lemma pull_cube {x : Pair K} (hx : x ∈ cube K) : pull e x ∈ cube I :=
  ⟨⟨fun i => hx.1.1 (e i),fun i => hx.1.2 (e i)⟩,
    ⟨fun i => hx.2.1 (e i),fun i => hx.2.2 (e i)⟩⟩

def transport (J : Strict I) : Strict K where
  q := fun i => J.q (e.symm i)
  J := J.J ∘ pull e
  rational := pull_poly e J.rational
  density i := J.density (e.symm i)
  pos _ hx := J.pos _ (pull_cube e hx)
  hessian i j x hx := by
    rw [partial_pull,partial_pull]
    exact J.hessian _ _ _ (pull_cube e hx)
  balance i w hw := by
    rw [partial_pull,partial_pull]
    exact J.balance (e.symm i) (w ∘ e) ⟨fun k => hw.1 (e k),fun k => hw.2 (e k)⟩

theorem finite_score {r : ℝ} (hr : r ∈ scores) :
    ∃ n : ℕ, 0 < n ∧ ∃ F : Strict (Fin n), ∀ w : Fin n → ℝ,
      (∀ i, 0 ≤ w i ∧ w i ≤ (F.q i:ℝ)) → F.J (w,w) / F.J (1,0) ≤ r := by
  obtain ⟨I,fi,hi,de,F,M,hM,rfl⟩ := hr
  let e := Fintype.equivFin I
  refine ⟨Fintype.card I,Fintype.card_pos,transport e F,?_⟩
  intro w hw
  have hle : F.J (w ∘ e,w ∘ e) ≤ M := by
    apply hM.2
    refine ⟨w ∘ e,?_,rfl⟩
    intro i
    have h := hw (e i)
    simpa [transport] using h
  have hpos := F.pos (1,0) (by exact ⟨⟨zero_le_one,le_rfl⟩,⟨le_rfl,zero_le_one⟩⟩)
  exact div_le_div_of_nonneg_right hle hpos.le

end Tight.Search
#print axioms Tight.Search.finite_score
