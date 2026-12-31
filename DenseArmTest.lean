import DenseArmError
import StageUniform

/-! Fixing the sparse state and averaging only its colors gives one
    submodular test on the dense coordinates. No condition on the test's
    input outside the dense classes is needed. -/
noncomputable section
namespace Tight.FiniteLP.Stage
open Finset Tight.Sampling Tight.Compare Tight.LocalMoves Tight.DenseArm
variable {n : ℕ} (s : Stage) (u : Point (Fin n)) (a : State (Fin n) (s.Color n))
    {f : Finset (Fin n) → ℝ} {r : ℚ} {V : ℝ}
    {P : Finset (Fin n) → Prop} {test : Finset (Fin n) → Bool}

def armTest (r : ℚ) (f : Finset (Fin n) → ℝ) (D : Finset (Fin n)) :=
  draw (s.colorList n) (fun _ => (r:ℝ))
    (LocalBound.payoff f (D.filter (fun i => s.dense (u.x i))) a.W a.c)

def armMean (r : ℚ) (f : Finset (Fin n) → ℝ) (x : Fin n → ℝ) :=
  draw (List.finRange n) x (s.armTest u a r f)

lemma armTest_eq {D : Finset (Fin n)} (hd : ∀ i ∈ D, s.dense (u.x i)) (r : ℚ) :
    s.armTest u a r f D = draw (s.colorList n) (fun _ => (r:ℝ))
      (LocalBound.payoff f D a.W a.c) := by
  rw [armTest,filter_true_of_mem hd]

lemma armTest_X {D : Finset (Fin n)} (hd : ∀ i ∈ D, s.dense (u.x i)) (X : s.g.Diag) :
    s.armTest u a (s.colorProb X) f D =
      ∑ O, (s.openMass X O:ℝ) * f (LocalBound.sample D a.W a.c O) := by
  rw [s.armTest_eq u a hd]
  simp_rw [s.mass_eq]
  exact (product_law (s.fullColors n).1 _).symm

lemma armTest_nonneg (hn : ∀ U, 0 ≤ f U) (hr : 0 ≤ r ∧ r ≤ 1)
    (D : Finset (Fin n)) : 0 ≤ s.armTest u a r f D :=
  draw_nonneg (fun _ => hn _) (fun _ => by exact_mod_cast hr)

lemma armTest_submod (hf : Submodular f) (hr : 0 ≤ r ∧ r ≤ 1) :
    Submodular (s.armTest u a r f) := by
  let G (D : Finset (Fin n)) := LocalBound.payoff f
    (D.filter (fun i => s.dense (u.x i))) a.W a.c
  have ht (U T : Finset (Fin n)) :
      s.armTest u a r f U + s.armTest u a r f T =
      draw (s.colorList n) (fun _ => (r:ℝ)) (fun O => G U O + G T O) := by
    simpa only [armTest,G,one_mul] using
      (draw_linear (l := s.colorList n) (z := fun _ => (r:ℝ)) (f := G U) (g := G T) 1 1).symm
  intro U T
  rw [ht,ht]
  apply draw_mono (fun _ => by exact_mod_cast hr)
  intro O
  let Z := fun D : Finset (Fin n) => LocalBound.sample
    (D.filter fun i => s.dense (u.x i)) a.W a.c O
  have hu : Z (U ∪ T) = Z U ∪ Z T := by
    ext i
    simp only [Z,LocalBound.sample,mem_union,mem_filter]
    tauto
  have hi : Z (U ∩ T) = Z U ∩ Z T := by
    ext i
    simp only [Z,LocalBound.sample,mem_union,mem_inter,mem_filter]
    tauto
  change f (Z (U ∪ T)) + f (Z (U ∩ T)) ≤ f (Z U) + f (Z T)
  rw [hu,hi]
  exact hf _ _

lemma armTest_bound (M : Packing.Independent P) (ht : ∀ Y, test Y = true ↔ P Y)
    (hw : s.res u P a.W) (hf : Submodular f) (hn : ∀ U, 0 ≤ f U)
    (ho : ∀ U, P U → f U ≤ V) (hr : 0 ≤ r ∧ r ≤ 1) (hu : r ≤ (s.g.L:ℚ)/s.M)
    (D : Finset (Fin n)) :
    s.armTest u a r f D ≤ ((s.g.Kpass:ℝ)-1)*V :=
  s.sample_bound u a M ht hw hf hn ho (fun _ h => (mem_filter.mp h).2) hr hu

lemma armMean_support (hf : Submodular f) (hr : 0 ≤ r ∧ r ≤ 1) :
    LineSupport (s.armMean u a r f) :=
  draw_support ⟨List.nodup_finRange _,fun x => List.mem_finRange x⟩
    (s.armTest_submod u a hf hr)

lemma armMean_bound (M : Packing.Independent P) (ht : ∀ Y, test Y = true ↔ P Y)
    (hw : s.res u P a.W) (hf : Submodular f) (hn : ∀ U, 0 ≤ f U)
    (ho : ∀ U, P U → f U ≤ V) (hr : 0 ≤ r ∧ r ≤ 1) (hu : r ≤ (s.g.L:ℚ)/s.M)
    (x : Fin n → ℝ) (hx : ProbVec x) :
    0 ≤ s.armMean u a r f x ∧ s.armMean u a r f x ≤ (s.g.Kpass:ℝ)*V := by
  refine ⟨draw_nonneg (s.armTest_nonneg u a hn hr) hx,?_⟩
  have hv := (hn _).trans (ho _ M.empty)
  have h := draw_mono (l := List.finRange n) hx
    (g := fun _ => (s.g.Kpass:ℝ)*V) (fun D =>
      (s.armTest_bound u a M ht hw hf hn ho hr hu D).trans
        (mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) hv))
  rwa [draw_const] at h

lemma armTest_bound_add (M : Packing.Independent P) (ht : ∀ Y, test Y = true ↔ P Y)
    (hw : s.res u P a.W) (hf : Submodular f) (hn : ∀ U, 0 ≤ f U)
    (ho : ∀ U, P U → f U ≤ V) (hr : 0 ≤ r ∧ r ≤ 1) (hu : r ≤ (s.g.L:ℚ)/s.M)
    (D T : Finset (Fin n)) (hT : P T) :
    s.armTest u a r (fun U => f (U ∪ T)) D ≤ (s.g.Kpass:ℝ)*V := by
  let A := D.filter (fun i => s.dense (u.x i))
  let g := LocalBound.payoff f A a.W a.c
  have h : draw (s.colorList n) (fun _ => (r:ℝ)) (fun O => g O + V) =
      s.armTest u a r f D + V := by
    simpa only [armTest,g,A,one_mul,draw_const] using
      (draw_linear (l := s.colorList n) (z := fun _ => (r:ℝ)) (f := g) (g := fun _ => V) 1 1)
  apply le_trans (b := s.armTest u a r f D + V)
  · rw [← h]
    apply draw_mono (fun _ => by exact_mod_cast hr)
    intro O
    let Z := LocalBound.sample A a.W a.c O
    change f (Z ∪ T) ≤ f Z + V
    linarith only [hf Z T,hn (Z ∩ T),ho _ hT]
  linarith only [s.armTest_bound u a M ht hw hf hn ho hr hu D]

end Tight.FiniteLP.Stage
#print axioms Tight.FiniteLP.Stage.armMean_bound
#print axioms Tight.FiniteLP.Stage.armMean_support
#print axioms Tight.FiniteLP.Stage.armTest_bound_add
