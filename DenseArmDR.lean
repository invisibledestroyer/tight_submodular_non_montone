import DenseArmNode

/-! Purely dense DR rows. The test can include a fixed set or a
convex combination of the two payoffs. -/
noncomputable section
namespace Tight.FiniteLP.Stage
open Finset Tight.Sampling Tight.Compare Tight.LocalMoves Tight.DenseArm Mesh
variable {n : ℕ} {Ω : Type} [Fintype Ω] (s : Stage) (u : Point (Fin n))
  (a : State (Fin n) (s.Color n)) (T : Finset (Fin n)) {f : Finset (Fin n) → ℝ}
  {r : ℚ} {V : ℝ} {μ : Ω → ℝ} {Y : (Fin n → ℝ) → Ω → Finset (Fin n)}
  {X Z : s.g.Node} {j : Fin s.g.d} {b : Bool}

lemma nodeMean_DR (hf : Submodular f) (hr : 0 ≤ r ∧ r ≤ 1)
    (hXZ : X ≤ Z) (he : s.g.edge Z (some (j,b))) :
    let F := fun x => s.armMean u a r f (s.nodeRate u T x)
    F (s.g.step Z (some (j,b))) - F Z ≤ F (s.g.step X (some (j,b))) - F X := by
  have he' := edge_of_le hXZ he
  apply draw_DR ⟨List.nodup_finRange _,fun i => List.mem_finRange i⟩
    (s.armTest_submod u a hf hr) (s.nodeRate_prob u T _) (s.nodeRate_prob u T _)
    (s.nodeRate_prob u T _) (s.nodeRate_prob u T _)
    (s.nodeRate_mono u T (lt_step he').le) (s.nodeRate_mono u T hXZ)
  · rw [s.nodeRate_step u T he,s.nodeRate_step u T he']
    exact fun i => add_le_add_left (s.nodeRate_mono u T hXZ i) _
  intro i
  simp only [s.nodeRate_step u T he,s.nodeRate_step u T he',bump,add_sub_cancel_left]

lemma node_cost (hV : 0 ≤ V) :
    4*(s.ζ*((s.g.Kpass:ℝ)*V))/s.g.h ≤ (s.g.kpass s.η:ℝ)*V := by
  have hK : (0:ℝ) ≤ s.g.Kpass := by exact_mod_cast s.g.Kpass_pos.le
  have hγ : (0:ℝ) < s.γ := by exact_mod_cast s.γ_pos
  have hζ : (0:ℝ) ≤ s.ζ := by exact_mod_cast s.ζ_pos.le
  have hA : (0:ℝ) ≤ s.a := by exact_mod_cast s.a_range.1.le
  have hn : (0:ℝ) ≤ 2*(s.γ*((s.g.Kpass:ℝ)*V)/s.a)/s.g.h :=
    div_nonneg (mul_nonneg (by norm_num) (div_nonneg
      (mul_nonneg hγ.le (mul_nonneg hK hV)) hA)) s.g.h_pos.le
  have hc := div_le_div_of_nonneg_left (show (0:ℝ) ≤ 2*(s.ζ*((s.g.Kpass:ℝ)*V)) by
    positivity) hγ s.γ_h
  have he := s.arm_cost hV
  simp only [div_eq_mul_inv] at hn hc he ⊢
  linarith only [he,hn,hc]

lemma node_close (hf : Submodular f) (hn : ∀ U, 0 ≤ f U) (hr : 0 ≤ r ∧ r ≤ 1)
    (hb : ∀ D, s.armTest u a r f D ≤ (s.g.Kpass:ℝ)*V)
    (happ : ∀ x, s.nodeAllowed u x → s.ArmApprox μ Y x) (X : s.g.Node) :
    |s.armEval u a r f μ Y (s.nodeRate u T X) - s.armMean u a r f (s.nodeRate u T X)|
      ≤ s.ζ*((s.g.Kpass:ℝ)*V) := by
  obtain ⟨hl,hu⟩ := happ _ (s.nodeRate_allowed u T X) _
    (s.armTest_submod u a hf hr) (s.armTest_nonneg u a hn hr)
  have hK : 0 ≤ (s.g.Kpass:ℝ)*V := (s.armTest_nonneg u a hn hr ∅).trans (hb ∅)
  have h := draw_mono (l := List.finRange n) (s.nodeRate_prob u T X)
    (g := fun _ => (s.g.Kpass:ℝ)*V) hb
  rw [draw_const] at h
  have hζ : (0:ℝ) ≤ s.ζ := by exact_mod_cast s.ζ_pos.le
  unfold armEval armMean
  exact abs_le.mpr ⟨by linarith only [hl,mul_le_mul_of_nonneg_left h hζ],
    by linarith only [hu,mul_nonneg hζ hK]⟩

theorem node_DR (hf : Submodular f) (hn : ∀ U, 0 ≤ f U) (hr : 0 ≤ r ∧ r ≤ 1)
    (hb : ∀ D, s.armTest u a r f D ≤ (s.g.Kpass:ℝ)*V)
    (happ : ∀ x, s.nodeAllowed u x → s.ArmApprox μ Y x)
    (hXZ : X ≤ Z) (he : s.g.edge Z (some (j,b))) :
    let F := fun x => s.armEval u a r f μ Y (s.nodeRate u T x)
    (F (s.g.step Z (some (j,b))) - F Z)/s.g.h ≤
      (F (s.g.step X (some (j,b))) - F X)/s.g.h + (s.g.kpass s.η:ℝ)*V := by
  have hK : (0:ℝ) < s.g.Kpass := by exact_mod_cast s.g.Kpass_pos
  have hV := nonneg_of_mul_nonneg_right ((s.armTest_nonneg u a hn hr ∅).trans (hb ∅)) hK
  have hc (x : s.g.Node) := abs_le.mp (s.node_close u a T hf hn hr hb happ x)
  have hs := s.nodeMean_DR u a T hf hr hXZ he
  dsimp only at hs ⊢
  refine le_trans ?_ (add_le_add_right (s.node_cost hV) _)
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ s.g.h_pos.le
  linarith only [hs,(hc X).2,(hc Z).1,(hc (s.g.step Z (some (j,b)))).2,
    (hc (s.g.step X (some (j,b)))).1]

end Tight.FiniteLP.Stage
#print axioms Tight.FiniteLP.Stage.nodeMean_DR
#print axioms Tight.FiniteLP.Stage.node_DR
