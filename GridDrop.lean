import GridCapped

/-! (8.6) 的有限差商版。用反单调性分别换成公共偏移核、伸缩核的平移。 -/
noncomputable section
namespace Tight.FiniteLP.Mesh
variable {g : Mesh} {x : g.Space} {η σ L t M : ℝ} {F : g.Space → ℝ}

lemma const_shift_norm {ι : Type} [Fintype ι] (ht : 0 ≤ t) :
    ‖fun _ : ι => t‖ ≤ t := by
  simpa [Real.norm_eq_abs,abs_of_nonneg ht] using (pi_norm_const_le (ι := ι) t)

lemma scaled_dense (h : Widths η σ) (x : g.Space) (j : Fin g.d) (b : Bool)
    (θ : Stretch) (ht : 0 ≤ t) (u : g.Shared) :
    addShared (scaled η (x + t • stepVec (some (j,b))) θ) u ≤
      addShared (scaled η x θ) (u + fun _ => t) := by
  rintro (_ | p)
  · simp [addShared,scaled,stepVec,ht]
  have hp := (stepVec_range (some (j,b)) (some p))
  have e := mul_le_of_le_one_left (mul_nonneg ht hp.1) (show 1-2*η ≤ 1 by linarith only [h.he])
  simp only [addShared,scaled,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  linarith only [e,mul_le_of_le_one_right ht hp.2]

lemma scaled_sparse (h : Widths η σ) (hx : 0 < x none) (ht : 0 ≤ t)
    {θ : Stretch} (hθ : ∀ i, |θ i - middle η i| < η/2) :
    scaled η (x+t • stepVec none) θ ≤
      scaled η x (θ + fun _ => 2*t / x none) := by
  rintro (_ | j)
  · have he := (abs_lt.mp (hθ ())).2
    rw [middle] at he
    have hθ' : θ () ≤ 2 := by linarith only [he,h.he']
    simp only [scaled,Pi.add_apply,Pi.smul_apply,smul_eq_mul,stepVec,Pi.single_eq_same,mul_one]
    rw [add_mul,div_mul_cancel₀ _ hx.ne']
    linarith only [mul_le_mul_of_nonneg_right hθ' ht]
  simp [scaled,stepVec]

lemma Widths.dense_drop (h : Widths η σ) (hl : Kernel.Cost (g.center η) (η/4) L)
    (hf : Continuous F) (ha : Antitone F) (hm : 0 ≤ M) (hb : ∀ z, |F z| ≤ M)
    (x : g.Space) (j : Fin g.d) (b : Bool) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    mollify η σ F x - mollify η σ F (x+t • stepVec (some (j,b))) ≤ L*M*t := by
  have hc (u : g.Space) : Continuous (fun θ => alongPairs η σ F (scaled η u θ)) :=
    (pairs_smooth h.he h.hs hf).continuous.comp (contScaled u η)
  apply Kernel.mean_drop (half_pos h.he) (hc _) (hc _)
  intro θ _
  let s : g.Shared := fun _ => t
  have hs : ‖s‖ ≤ t := const_shift_norm ht
  let f := fun u => narrow σ F (addShared (scaled η x θ) u)
  let z := x+t • stepVec (some (j,b))
  have h₁ : Kernel.mean (g.center η) (η/4) (fun u => f (u+s)) ≤
      alongPairs η σ F (scaled η z θ) := by
    apply Kernel.mean_le (show 0 < η/4 by linarith only [h.he])
      ((narrow_cont h.hs hf (scaled η x θ)).comp (continuous_id.add continuous_const))
      (narrow_cont h.hs hf _)
    intro u _
    exact narrow_mono h.hs hf ha (scaled_dense h _ _ _ _ ht u)
  have h₂ := hl.2 f M (narrow_cont h.hs hf _) (fun _ => narrow_bound h.hs hf hb _) s
    (hs.trans ht')
  have h₃ := (abs_le.mp (h₂.trans (mul_le_mul_of_nonneg_left hs (mul_nonneg hl.1 hm)))).1
  change Kernel.mean (g.center η) (η/4) f - alongPairs η σ F (scaled η z θ) ≤ L*M*t
  linarith only [h₁,h₃]

lemma Widths.sparse_drop (h : Widths η σ) (hl : Kernel.Cost (middle η) (η/2) L)
    (hf : Continuous F) (ha : Antitone F) (hm : 0 ≤ M) (hb : ∀ z, |F z| ≤ M)
    (hx : 0 < x none) (ht : 0 ≤ t) (ht' : 2*t ≤ x none) :
    mollify η σ F x - mollify η σ F (x+t • stepVec none) ≤ (2*L*M/x none)*t := by
  let s : Stretch := fun _ => 2*t / x none
  have hs : ‖s‖ ≤ 2*t / x none := const_shift_norm (div_nonneg (by positivity) hx.le)
  let f := fun θ => alongPairs η σ F (scaled η x θ)
  let z := x+t • stepVec none
  have hc (a : g.Space) : Continuous (fun θ => alongPairs η σ F (scaled η a θ)) :=
    (pairs_smooth h.he h.hs hf).continuous.comp (contScaled a η)
  have h₁ : Kernel.mean (middle η) (η/2) (fun θ => f (θ+s)) ≤ mollify η σ F z := by
    apply Kernel.mean_le (half_pos h.he) ((hc x).comp (continuous_id.add continuous_const)) (hc z)
    intro θ hθ
    exact h.pairs_mono hf ha (scaled_sparse h hx ht hθ)
  have h₂ := hl.2 f M (hc x) (fun _ => h.pairs_bound hf hb _) s
    (hs.trans ((div_le_one hx).mpr ht'))
  have h₃ := (abs_le.mp (h₂.trans (mul_le_mul_of_nonneg_left hs (mul_nonneg hl.1 hm)))).1
  change Kernel.mean (middle η) (η/2) f - mollify η σ F z ≤ _
  rw [show 2*L*M/x none*t = L*M*(2*t/x none) by ring]
  linarith only [h₁,h₃]

end Tight.FiniteLP.Mesh
#print axioms Tight.FiniteLP.Mesh.Widths.dense_drop
#print axioms Tight.FiniteLP.Mesh.Widths.sparse_drop
