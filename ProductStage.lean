import ProductBlend

namespace Tight.FiniteLP
open Tight.Sampling Tight.Compare
variable {I : Type}

/-- A rational fractional vector, with the bounds used in the comparison proof. -/
structure Point (I : Type) where
  x : I → ℚ
  lo : ∀ i, 0 ≤ x i
  hi : ∀ i, x i ≤ 1

noncomputable def Point.real (u : Point I) (i : I) : ℝ := u.x i

namespace Stage
variable (s : Stage) (u : Point I) [DecidableEq I] (O : Finset I)

def retained : Finset I := O.filter fun e => ¬s.skip (u.x e)

noncomputable section

def product : ProductMap s.g I where
  prob X e := s.blend X (u.x e) (decide (e ∈ O))
  add e := s.shift (u.x e) (decide (e ∈ O))
  coeff i e := s.rate (u.x e) (decide (e ∈ O)) i
  raw X e := by
    have h := s.blend_range (u.lo e) (u.hi e) (decide (e ∈ O)) X
    have hh := s.shift_nn (u.x e) (decide (e ∈ O))
    dsimp only
    exact_mod_cast (show 0 ≤ s.blend X (u.x e) (decide (e ∈ O)) ∧ s.blend X (u.x e) (decide (e ∈ O)) ≤ 1 from
      ⟨h.1,(le_add_of_nonneg_right hh).trans h.2⟩)
  moved X e := by
    have h := s.blend_range (u.lo e) (u.hi e) (decide (e ∈ O)) X
    simp only [Pi.add_apply]
    exact_mod_cast And.intro (add_nonneg h.1 (s.shift_nn (u.x e) (decide (e ∈ O)))) h.2
  pos e := by exact_mod_cast s.shift_nn (u.x e) (decide (e ∈ O))
  nn i e := by exact_mod_cast s.rate_nn (u.lo e) (u.hi e) (decide (e ∈ O)) i
  jump X i he e := by
    unfold Mesh.h
    have h := congrArg (fun q : ℚ => (q:ℝ)) (s.blend_jump he (u.x e) (decide (e ∈ O)))
    simpa only [Rat.cast_sub,Rat.cast_div,Rat.cast_one,Rat.cast_natCast,Rat.cast_mul] using h

def base (X : s.g.Diag) (e : I) : ℝ := s.y X (u.x e)

lemma product_diag (X : s.g.Diag) : (s.product u O).prob X.val = s.base u X := by
  funext e
  simp [product,blend_diag,base]

lemma blend_corner (v : ℚ) (o : Bool) : s.blend s.g.corner v o = s.label v o := by
  by_cases hd : s.dense v <;> simp [blend,corner_bias,hd,label]

lemma corner_lower {e : I} (h : e ∈ s.retained u O) :
    1-(s.η:ℝ) ≤ (s.product u O).arg true s.g.corner e := by
  obtain ⟨ho,hs⟩ := Finset.mem_filter.mp h
  simp only [ProductMap.arg,if_true,product,Pi.add_apply,blend_corner,decide_eq_true ho]
  rcases s.cases (u.x e) with hv|hv|hv
  · simp only [shift,hv,label,s.exclusive hv,false_and,if_false,if_true,
      and_self,Rat.cast_zero,zero_add]
    exact_mod_cast s.ξ_lower
  · exact (hs hv).elim
  simp only [label,hv,and_self,if_true]
  exact le_add_of_le_of_nonneg (by exact_mod_cast (s.keep_bounds hv (u.hi e)).1)
    (by exact_mod_cast s.shift_nn (u.x e) true)

lemma corner_out {e : I} (h : e ∉ s.retained u O) :
    (s.product u O).arg true s.g.corner e = 0 := by
  by_cases ho : e ∈ O
  · have hs : s.skip (u.x e) := not_not.mp (fun h' => h (Finset.mem_filter.mpr ⟨ho,h'⟩))
    have hd : ¬s.dense (u.x e) := hs.2.not_ge
    have hn : ¬s.sparse (u.x e) := hs.1.not_ge
    simp [ProductMap.arg,product,blend_corner,label,shift,hd,hn]
  simp [ProductMap.arg,product,blend_corner,ho,label,shift]

lemma witness [Fintype I] {l : List I} {f : Finset I → ℝ}
    (hl : Full l) (hf : Submodular f) (hn : ∀ U, 0 ≤ f U) :
    (1-(s.η:ℝ)) * f (s.retained u O) ≤ (s.product u O).val l f true s.g.corner := by
  let z := (s.product u O).arg true s.g.corner
  obtain ⟨hp,hw⟩ := product_probabilities hl.1 ((s.product u O).range true s.g.corner)
  have h := witness_marginals hf hn hp hw (s.retained u O) id
    (a := (s.η:ℝ)) (b := 0) (by exact_mod_cast s.pos.le) le_rfl
    (fun e he => by rw [marginal_mean hl]; exact s.corner_lower u O he)
    (fun e he => by rw [marginal_mean hl]; exact (s.corner_out u O he).le)
  rw [sub_zero,product_law (z := z) hl.1 f] at h
  exact h

end
end Stage
end Tight.FiniteLP
#print axioms Tight.FiniteLP.Stage.product
#print axioms Tight.FiniteLP.Stage.witness
