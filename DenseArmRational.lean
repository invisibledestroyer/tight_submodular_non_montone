import DenseArmProg

/-! The prefix algorithm needs only a sampler at rational arguments.
Agreement is required solely at the allowed levels. -/
namespace Tight.FiniteLP.Stage
open Finset Tight.Exec Tight.LocalMoves Tight.DenseArm
variable {n : ℕ} {A R : Type} [Fintype A] [Encodable A] (s : Stage)
    (u : Point (Fin n)) (c : Coupled s u A) (a : State (Fin n) (s.Color n))
    (B : (Fin n → ℚ) → A → Finset (Fin n))

def nodeProbeQ (j : s.g.Dense) (U : Finset (Fin n)) (i : Fin n) : ℚ :=
  if s.dense (u.x i) then s.nodeLevel (j.1.val (some (s.idx (u.x i),true)))
    (decide (i ∈ U ∩ s.armSet u j.2)) else 0

lemma nodeProbe_cast (j : s.g.Dense) (U : Finset (Fin n)) :
    (fun i => (s.nodeProbeQ u j U i:ℝ)) =
      bump (s.nodeRate u ∅ j.1.val) (U ∩ s.armSet u j.2) ((s.q:ℝ)*s.γ) := by
  funext i
  by_cases hd : s.dense (u.x i)
  · by_cases hi : i ∈ U ∩ s.armSet u j.2 <;>
      simp only [nodeProbeQ,hd,if_true,nodeRate,Mesh.coord_pair j.1,bump,nodeLevel,hi] <;>
      simp [Mesh.coordQ]
  have hi : i ∉ U ∩ s.armSet u j.2 :=
    fun h => hd ((s.arm_mem u _ _).mp (mem_inter.mp h).2).1
  simp only [nodeProbeQ,if_neg hd,Rat.cast_zero,bump,if_neg hi,add_zero,nodeRate]

lemma nodeProbe_allowed (j : s.g.Dense) (U : Finset (Fin n)) :
    s.nodeAllowed u (fun i => (s.nodeProbeQ u j U i:ℝ)) := by
  rw [s.nodeProbe_cast]
  exact s.nodeRate_boost u ∅ j.1.val (fun i hi => ((s.arm_mem u _ _).mp (mem_inter.mp hi).2).1)

def nodePricesQ [Field R] (p : A → ℚ) : Prog (Fin n) R (s.g.Dense → Fin n → R) :=
  s.nodePricesRead u a p (fun j U => B (s.nodeProbeQ u j U))

theorem nodePricesQ_pure [Field R] (p : A → ℚ) :
    (s.nodePricesQ u a B p : Prog (Fin n) R _).Pure := by
  apply batch_pure
  intro j
  apply chain_pure
  exact fun _ => Table.evaluate_pure _ _

theorem nodePricesQ_safe
    (hB : ∀ x : Fin n → ℚ, s.nodeAllowed u (fun i => (x i:ℝ)) →
      B x = c.Y (fun i => (x i:ℝ)))
    (E : Env (Fin n) ℝ) (w : Rate) :
    (s.nodePricesQ u a B c.w).Safe E w (s.nodePricesCost n (Fintype.card A) w)
      (· = s.nodePrice u a E.value (fun o => (c.w o:ℝ)) c.Y) := by
  have h : (fun j U => B (s.nodeProbeQ u j U)) = s.nodeInput u c := by
    funext j U
    rw [hB _ (s.nodeProbe_allowed u j U),s.nodeProbe_cast]
    rfl
  rw [nodePricesQ,h]
  exact s.nodePrices_safe u c a E w

end Tight.FiniteLP.Stage
#print axioms Tight.FiniteLP.Stage.nodePricesQ_pure
#print axioms Tight.FiniteLP.Stage.nodePricesQ_safe
