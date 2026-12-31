import DenseArmCoupling

/-! Rational dense bias levels, with zero entries on all other elements.
Changing one dense coordinate of the mesh moves exactly the specified arm. -/
noncomputable section
namespace Tight.FiniteLP.Stage
open Finset Tight.DenseArm Tight.Sampling Mesh
variable {n : ℕ} (s : Stage) (u : Point (Fin n)) (T : Finset (Fin n))
  {X Z : s.g.Node} {j : Fin s.g.d} {b : Bool}

def nodeRate (X : s.g.Node) (i : Fin n) : ℝ :=
  if s.dense (u.x i) then
    (s.denseRate (coordQ X (some (s.idx (u.x i),decide (i ∈ T)))):ℝ)
  else 0

def nodeArm (j : Fin s.g.d) (b : Bool) :=
  if b then s.armSet u j ∩ T else s.armSet u j \ T

def nodeLevel (k : Fin (s.g.m+1)) (b : Bool) : ℚ :=
  s.denseRate (k.val / (s.g.m:ℚ)) + if b then s.q*s.γ else 0

def nodeAllowed (x : Fin n → ℝ) :=
  ∀ i, if s.dense (u.x i) then
    ∃ k b, x i = (s.nodeLevel k b:ℝ)
  else x i = 0

lemma nodeLevel_range (k : Fin (s.g.m+1)) (b : Bool) :
    s.a/2 ≤ s.nodeLevel k b ∧ s.nodeLevel k b ≤ 1-s.a/2 := by
  have hz : 0 ≤ k.val / (s.g.m:ℚ) := by positivity
  have hu : k.val / (s.g.m:ℚ) ≤ 1 :=
    (div_le_one s.g.m_q).mpr (by exact_mod_cast Nat.le_of_lt_succ k.isLt)
  obtain ⟨h₁,h₂⟩ := s.denseRate_level hz hu
  have hn := mul_nonneg s.q_range.1.le s.γ_pos.le
  cases b <;> simp only [nodeLevel,Bool.false_eq_true,if_true,if_false] <;>
    constructor <;> linarith only [h₁,h₂,hn]

lemma nodeRate_boost (X : s.g.Node) {U : Finset (Fin n)} (hd : ∀ i ∈ U, s.dense (u.x i)) :
    s.nodeAllowed u (bump (s.nodeRate u T X) U ((s.q:ℝ)*s.γ)) := by
  intro i
  by_cases hi : s.dense (u.x i)
  · rw [if_pos hi]
    refine ⟨X (some (s.idx (u.x i),decide (i ∈ T))),decide (i ∈ U),?_⟩
    by_cases h : i ∈ U <;> simp [bump,nodeLevel,nodeRate,hi,h,coordQ]
  have h : i ∉ U := fun e => hi (hd i e)
  simp [nodeRate,hi,bump,h]

lemma nodeRate_allowed (X : s.g.Node) : s.nodeAllowed u (s.nodeRate u T X) := by
  simpa only [bump_empty] using s.nodeRate_boost u T X (U := ∅) (by simp)

lemma nodeRate_interior (X : s.g.Node) (j : Fin s.g.d) :
    Interior (s.nodeRate u T X) (s.armSet u j) s.a := by
  intro i hi
  rw [nodeRate,if_pos ((s.arm_mem u j i).mp hi).1]
  exact_mod_cast s.denseRate_range (coord_nn X _) (coord_arm X _ _)

lemma nodeRate_prob (X : s.g.Node) : ProbVec (s.nodeRate u T X) := by
  intro i
  by_cases hi : s.dense (u.x i)
  · have h := s.nodeRate_interior u T X (s.idx (u.x i)) i
      ((s.arm_mem u _ _).mpr ⟨hi,rfl⟩)
    have h₀ : (0:ℝ) ≤ s.a := by exact_mod_cast s.a_range.1.le
    exact ⟨h₀.trans h.1,h.2.trans (sub_le_self _ h₀)⟩
  simp [nodeRate,hi]

lemma nodeRate_diag (X : s.g.Diag) : s.nodeRate u T X.val = s.nodeRate u ∅ X.val := by
  funext i
  simp only [nodeRate,coord_pair X]

lemma nodeRate_mono (he : X ≤ Z) : s.nodeRate u T X ≤ s.nodeRate u T Z := by
  intro i
  by_cases hi : s.dense (u.x i)
  · rw [nodeRate,nodeRate,if_pos hi,if_pos hi,Rat.cast_le]
    exact add_le_add_right (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (by exact_mod_cast Fin.le_def.mp (he
        (some (s.idx (u.x i),decide (i ∈ T))))) s.g.m_q.le) s.q_range.1.le) _
  simp [nodeRate,hi]

lemma nodeArm_mem (j : Fin s.g.d) (b : Bool) (i : Fin n) :
    i ∈ s.nodeArm u T j b ↔ s.dense (u.x i) ∧
      (s.idx (u.x i),decide (i ∈ T)) = (j,b) := by
  cases b <;> simp [nodeArm,arm_mem,and_assoc]

lemma nodeArm_sub (j : Fin s.g.d) (b : Bool) : s.nodeArm u T j b ⊆ s.armSet u j := by
  cases b
  · exact sdiff_subset
  exact inter_subset_left

lemma nodeRate_sparse (_he : s.g.edge X none) :
    s.nodeRate u T (s.g.step X none) = s.nodeRate u T X := by
  funext i
  simp [nodeRate,coordQ,step_off]

lemma nodeRate_step (he : s.g.edge X (some (j,b))) :
    s.nodeRate u T (s.g.step X (some (j,b))) =
      bump (s.nodeRate u T X) (s.nodeArm u T j b) ((s.q:ℝ)*s.g.h) := by
  funext i
  simp only [bump,s.nodeArm_mem]
  by_cases hd : s.dense (u.x i)
  · have h := coord_delta he (some (s.idx (u.x i),decide (i ∈ T)))
    simp only [nodeRate,if_true,hd,true_and,denseRate,s.rational_h,
      Option.some.injEq,sub_eq_iff_eq_add] at h ⊢
    rw [h]
    by_cases h' : (s.idx (u.x i),decide (i ∈ T)) = (j,b) <;> simp [h'] <;> ring
  simp [nodeRate,hd]

lemma nodeRate_prev (hp : 0 < (X (some (j,b))).val) :
    s.nodeRate u T (s.g.prev X (some (j,b))) =
      bump (s.nodeRate u T X) (s.nodeArm u T j b) (-((s.q:ℝ)*s.g.h)) := by
  have h := s.nodeRate_step u T (edge_prev hp)
  rw [step_prev hp] at h
  rw [h,bump_add,add_neg_cancel,bump_zero]

end Tight.FiniteLP.Stage
#print axioms Tight.FiniteLP.Stage.nodeRate_boost
#print axioms Tight.FiniteLP.Stage.nodeRate_step
#print axioms Tight.FiniteLP.Stage.nodeRate_prev
