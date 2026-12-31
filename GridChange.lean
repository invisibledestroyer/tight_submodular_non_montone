import GridRef

noncomputable section
namespace Tight.FiniteLP.Mesh.Recipe
open Tight.Lift Tight.Saturation Set Filter

variable {g : Mesh} (S : Recipe g) {q : ℚ} {M : ℝ} {x : X g.d}

lemma short_mem (hx : box (g.addPair q) x) (hr : g.proj x 0 ≤ 4*S.B) :
    x ∈ Icc (0 : X g.d) (fun _ => (4*S.B,4*S.B)) := by
  rw [g.proj_zero] at hr
  refine ⟨fun i => ⟨(hx i).1,(hx i).2.2.1⟩,?_⟩
  intro i
  have ht : 1 ≤ 4*S.B := by linarith only [S.hb]
  refine ⟨(hx i).2.1.trans ht,?_⟩
  change (x i).2 ≤ 4*S.B
  by_cases hi : i = 0
  · subst i
    linarith only [hr,(hx 0).1]
  exact (show (x i).2 ≤ 1 by simpa [hi] using (hx i).2.2.2).trans ht

def Variation (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → t ≤ 1/4 → ∀ q : ℚ, ∀ x, box (g.addPair q) x →
    |S.corr t x - S.refCorr x| ≤ C*t ∧
    ∀ i j, |entry (S.corr t) x i j - entry S.refCorr x i j| ≤ C*t

theorem variation (hsl : S.Slack) : ∃ C, S.Variation C := by
  obtain ⟨C,hC,h⟩ := entry_variation (F := S.corr) S.joint_corr
    (isCompact_Icc (a := (0 : X g.d)) (b := fun _ => (4*S.B,4*S.B)))
  refine ⟨C,hC,?_⟩
  intro t ht ht' q x hx
  rcases le_or_gt (g.proj x 0) (4*S.B) with hr|hr
  · obtain ⟨h₀,h₂⟩ := h t ⟨ht,by linarith only [ht']⟩ x (S.short_mem hx hr)
    have he := S.local_face hsl hx
    rw [he.eq_of_nhds] at h₀
    exact ⟨h₀,fun i j => by rw [← entry_local he]; exact h₂ i j⟩
  have he := S.local_tail ht' hr
  have hn := mul_nonneg hC ht
  constructor
  · rwa [he.eq_of_nhds,sub_self,abs_zero]
  intro i j
  rwa [entry_local he,sub_self,abs_zero]

lemma eps_nn : 0 ≤ S.ε := by
  have hx := box_witness (g.pair_valid (q := 1/2) (by norm_num) (by norm_num))
  have h := S.table.dense _ (g.chart_region S.hB hx) ⟨0,g.hd⟩ [] (by simp)
  exact (abs_nonneg _).trans h

lemma ref_bound (hM : ∀ b, |Q S.B b| ≤ M) (hx : box (g.addPair q) x) :
    |S.refCorr x| ≤ g.d*((3+M)*S.ε) ∧
    ∀ i j, |entry S.refCorr x i j| ≤ g.d*((3+M)*S.ε) := by
  have h₀ : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have h₁ : S.ε ≤ (3+M)*S.ε :=
    le_mul_of_one_le_left S.eps_nn (by linarith)
  have hs (v : Fin g.d → ℝ) (hv : ∀ k, |v k| ≤ (3+M)*S.ε) :
      |∑ k, v k| ≤ g.d*((3+M)*S.ε) := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun k _ => hv k)
  constructor
  · exact hs (fun k => S.contribution k x) (fun k => (S.contribution_bound hM hx k).1.trans h₁)
  intro i j
  rw [S.ref_entry]
  exact hs _ (fun k => (S.contribution_bound hM hx k).2 i j)

def c₂ (M : ℝ) := ((3+M)*S.ε)/(g.h+S.σ)
lemma c₂_eq (M : ℝ) : S.c₂ M * (g.h+S.σ) = (3+M)*S.ε :=
  div_mul_cancel₀ _ (add_pos g.h_pos S.table.scales.hs).ne'

end Tight.FiniteLP.Mesh.Recipe
#print axioms Tight.FiniteLP.Mesh.Recipe.variation
#print axioms Tight.FiniteLP.Mesh.Recipe.ref_bound
