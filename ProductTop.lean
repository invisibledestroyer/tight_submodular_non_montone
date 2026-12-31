import ProductArms
import ProductOrder

namespace Tight.FiniteLP
open Tight.Sampling Tight.Compare Finset
variable {I : Type} [DecidableEq I]

def Mesh.topDiag (g : Mesh) : g.Diag := ⟨g.last, fun _ => rfl⟩

namespace Stage
variable (s : Stage) (u : Point I) (l : List I) (f : Finset I → ℝ)

def raised (U : Finset I) (e : I) :=
  s.y s.g.topDiag (u.x e) + s.shift (u.x e) (decide (e ∈ U))

noncomputable section
def up (U : Finset I) (e : I) : ℝ := s.raised u U e
def k (U : Finset I) :=
  draw l (s.up u U) f - draw l (s.base u s.g.topDiag) f
def price := gains (s.k u l f) (s.ordered u l)

lemma last_raw (O : Finset I) :
    (s.product u O).prob s.g.last = s.base u s.g.topDiag :=
  s.product_diag u O s.g.topDiag

lemma last_moved (O : Finset I) :
    (s.product u O).arg true s.g.last = s.up u O := by
  rw [ProductMap.arg,if_pos rfl,s.last_raw]
  funext e
  simp [up,raised,base,product]

lemma up_range (U : Finset I) : ProbVec (s.up u U) :=
  s.last_moved u U ▸ (s.product u U).range true s.g.last

lemma up_mono : Monotone (s.up u) := by
  intro U V h e
  by_cases hu : e ∈ U
  · simp [up,raised,hu,show e ∈ V from h hu]
  have hn := s.shift_nn (u.x e) (decide (e ∈ V))
  simp only [up,raised,decide_eq_false hu,show s.shift (u.x e) false = 0 by simp [Stage.shift]]
  exact_mod_cast add_le_add le_rfl hn

lemma k_zero : s.k u l f ∅ = 0 := by
  have he : s.up u ∅ = s.base u s.g.topDiag := by
    funext e
    simp [up,raised,Stage.shift,base]
  simp [k,he]

lemma k_submod [Fintype I] (hl : Full l) (hf : Submodular f) :
    Submodular (s.k u l f) := by
  intro A B
  have eq (e : I) : s.up u (A ∪ B) e - s.up u A e =
      s.up u B e - s.up u (A ∩ B) e := by
    by_cases ha : e ∈ A <;> by_cases hb : e ∈ B <;> simp [up,raised,ha,hb]
  have h := draw_DR hl hf (s.up_range u (A ∩ B)) (s.up_range u B)
    (s.up_range u A) (s.up_range u (A ∪ B)) (s.up_mono u inter_subset_right)
    (s.up_mono u inter_subset_left) (s.up_mono u subset_union_right) eq
  unfold k
  linarith only [h]

lemma k_restrict (hl : Full l) (O : Finset I) :
    s.k u l f ((s.ordered u l).toFinset ∩ O) = s.k u l f O := by
  have he : s.up u ((s.ordered u l).toFinset ∩ O) = s.up u O := by
    funext e
    by_cases hs : s.sparse (u.x e) <;>
      simp [up,raised,Stage.shift,(s.ordered_spec u l hl).2.1 e,hs]
  rw [k,k,he]

variable [Fintype I]

lemma top_eq (O : Finset I) (t : ℝ) (π : I → ℝ) :
    (s.grid u O l f t π).top = s.k u l f O := by
  simp only [grid,Mesh.rows,ProductMap.eval_D,ProductMap.val,s.last_moved]
  unfold k
  rw [show (s.product u O).arg false s.g.last = _ from s.last_raw u O]

lemma top_bounds (hl : Full l) (hf : Submodular f) (hn : ∀ U, 0 ≤ f U)
    {V : ℝ} (hv : 0 ≤ V)
    (hy : draw l (s.base u s.g.topDiag) f ≤ (s.g.Kpass:ℝ)*V) (O : Finset I) :
    (∑ i, s.price u l f i * vertex O i) ≤ s.k u l f O ∧
      -((s.g.kpass s.η:ℝ) * V) ≤ ∑ i, s.price u l f i * u.real i := by
  obtain ⟨hd,hm,hs⟩ := s.ordered_spec u l hl
  have hw : (s.threshold:ℝ)*((s.g.Kpass:ℝ)*V) ≤ (s.g.kpass s.η:ℝ)*V := by
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hv
    have he : s.threshold * s.g.Kpass ≤ s.g.kpass s.η := by
      rw [threshold,mul_comm,← div_eq_mul_one_div]
      exact s.K_small
    exact_mod_cast he
  have h := top_estimates (s.k_submod u l f hl hf) (s.k_zero u l f)
    (gains_prefix _ hd) (fun _ he => gains_off _ he)
    (fun U => by
      unfold k
      linarith only [draw_nonneg (l := l) hn (s.up_range u U),hy])
    (by exact_mod_cast (show 0 ≤ s.threshold from div_nonneg zero_le_one s.Mq.le))
    (fun e he => show 0 ≤ u.real e ∧ u.real e ≤ (s.threshold:ℝ) from by
      unfold Point.real
      exact_mod_cast And.intro (u.lo e) (show u.x e ≤ s.threshold from (hm e).mp he))
    hs hw O (o := vertex O) (fun _ => rfl)
  rw [s.k_restrict u l f hl] at h
  exact h

end
end Stage
end Tight.FiniteLP
#print axioms Tight.FiniteLP.Stage.k_submod
#print axioms Tight.FiniteLP.Stage.top_bounds
