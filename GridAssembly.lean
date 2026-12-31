import GridReady

noncomputable section
namespace Tight.FiniteLP.Mesh

variable {g : Mesh} {μ η σ B κ ε E H : ℝ}

lemma reachEnd_le (hB : 2 < B) (he : 0 < η) : 3*B + 1 ≤ reachEnd η B := by
  unfold reachEnd
  nlinarith

def lengthCost (μ η B : ℝ) := (1+η)*((1+reachEnd η B)/μ^2+2/η)

lemma ready_of_bounds (hw : Widths η σ) (hB : 2 < B) (hμ : 0 < μ)
    (hp : μ ≤ g.minRate) (hs : 3*η ≤ μ) (hm : g.h ≤ η/32)
    (hL : reachEnd η B < g.L) (hD : ControlD g.d η E)
    (hdiag : ControlDiag g.d μ η (reachEnd η B) H)
    (hk : lengthCost μ η B ≤ κ*(g.L-reachEnd η B))
    (hg : 48/(η*μ^2)*(g.h+σ) ≤ ε)
    (hh : H*(g.h+σ) ≤ min ε (κ/2)) : g.Ready μ η σ B κ ε E := by
  have he := hw.he
  have h3 := reachEnd_le hB he
  have ha : 1 ≤ reachEnd η B := by linarith only [hB,h3]
  have hl : 3*B ≤ g.L := by linarith only [h3,hL]
  have hm' : g.h ≤ η/2 := by linarith only [he,hm]
  have hy := g.sol_feas
  have h1 := g.sol_one
  have hf := smoothTable_contDiff he hw.hs g.sol
  have hsq := pow_le_pow_left₀ hμ.le hp 2
  have diag (w) (hw' : g.region B (dup w)) :=
    hdiag g rfl hp hL.le hm σ hw w (hw'.inside hl) (hw'.end_le he)
  refine ⟨hw,hf,(hf true).sub (hf false),hy.smooth_nonneg hw,?_,
    hy.smooth_D_nonneg hw,hy.smooth_D_part hw,?_,?_,hy.smooth_H hw,?_,?_,?_⟩
  · exact fun k x hx => hy.smooth_hessian hw k (hx.inside hl) ((hx.end_le he).trans hL.le)
  · intro x hx
    obtain ⟨u,v,w⟩ := hD g rfl σ hw hm' x (hx.inside hl)
      (by linarith only [hx.end_le he,hL])
    exact ⟨u,v,w B (by linarith only [hB])⟩
  · intro w hw'
    apply (hy.smooth_G hw h1 (hs.trans hp) ((hw'.region hB).inside hl) hw'.2.1
      (fun j => (hw'.2.2 j).2) (paired_dup w)).trans
    have t : 0 ≤ g.sol g.obj := g.priority hy.2
    exact add_le_add (mul_le_mul_of_nonneg_right (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by norm_num) hμ hp) he.le)) t)
      ((mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by norm_num)
        (by positivity) (mul_le_mul_of_nonneg_left hsq he.le))
        (add_nonneg g.h_pos.le hw.hs.le)).trans hg)
  · intro x hx
    refine hy.b_kappa hw h1 false hm' (hx.inside hl) ha
      (by linarith only [hx.end_le he]) hL ?_
    exact (mul_le_mul_of_nonneg_left (add_le_add
      (div_le_div_of_nonneg_left (by linarith only [ha]) (by positivity) hsq) le_rfl)
      (by linarith only [he])).trans hk
  · intro w hw'
    have h := (diag w hw').1.trans (le_min_iff.mp hh).2
    linarith only [h]
  · exact fun w hw' j l hl' => ((diag w hw').2 j l hl').trans (le_min_iff.mp hh).1

end Tight.FiniteLP.Mesh
#print axioms Tight.FiniteLP.Mesh.ready_of_bounds
