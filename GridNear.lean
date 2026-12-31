import GridGrowth

/-! 第 (8.2) 式的可比点证明。先按每对较小臂取整，所有误差都在
    延长线段之前计算，避免了对角线外的角点分数假设。 -/
noncomputable section
namespace Tight.FiniteLP.Mesh
variable {g : Mesh} {t : g.Space} {k ξ E A : ℝ} {y : g.Var → ℝ}

def h (g : Mesh) : ℝ := 1 / g.m
lemma h_pos (g : Mesh) : 0 < g.h := div_pos one_pos g.mpos

def lesser (t : g.Space) : g.Space
  | none => t none
  | some (j,_) => min (t (some (j,true))) (t (some (j,false)))

lemma lesser_le (t : g.Space) : lesser t ≤ t := by
  rintro (_ | ⟨j,_ | _⟩)
  · exact le_rfl
  · exact min_le_right _ _
  exact min_le_left _ _

lemma lesser_nonneg (ht : Inside t) (i : g.Axis) : 0 ≤ lesser t i := by
  rcases i with _ | ⟨j,b⟩
  · exact (ht _).1
  exact le_min (ht _).1 (ht _).1

def roundLevel (ht : Inside t) (hk : 1 ≤ k) : g.Diag :=
  let n := fun i => ⌊(g.m:ℝ) * (lesser t i / k)⌋₊
  have hn (i) : n i ≤ g.cap i := by
    have e : (n i : ℝ) ≤ g.cap i := (Nat.floor_le (mul_nonneg g.mpos.le
      (div_nonneg (lesser_nonneg ht _) (by linarith)))).trans
      ((mul_le_mul_of_nonneg_left ((div_le_self (lesser_nonneg ht _) hk).trans
        (lesser_le t i)) g.mpos.le).trans (ht i).2)
    exact_mod_cast e
  ⟨fun i => ⟨n i,Nat.lt_succ_of_le (hn i)⟩,fun _ => rfl⟩

lemma round_interval (ht : Inside t) (hk : 1 ≤ k) (i : g.Axis) :
    lesser t i / k - g.h ≤ loc (roundLevel ht hk).val i ∧
    loc (roundLevel ht hk).val i ≤ lesser t i / k := by
  have hn := Nat.floor_le (mul_nonneg g.mpos.le (div_nonneg (lesser_nonneg ht i)
    (by linarith : 0 ≤ k)))
  have hp := Nat.lt_floor_add_one ((g.m : ℝ) * (lesser t i / k))
  constructor
  · apply le_of_mul_le_mul_left _ g.mpos
    rw [loc_scale,h,mul_sub,mul_div_cancel₀ _ g.mpos.ne']
    exact sub_le_iff_le_add.mpr hp.le
  apply le_of_mul_le_mul_left _ g.mpos
  rw [loc_scale]
  exact hn

lemma round_candidate (ht : Inside t) (hk : 1 ≤ k)
    (hr : ∀ i, lesser t i ≤ k * g.rates i) : g.candidate (roundLevel ht hk) := by
  have hu (i) := (round_interval ht hk i).2.trans
    ((div_le_iff₀' (show 0 < k by linarith)).mpr (hr i))
  have hn (i) := mul_le_mul_of_nonneg_left (hu i) g.mpos.le
  simp only [loc_scale] at hn
  constructor
  · have hh := hn none
    rw [rates,mul_one] at hh
    exact_mod_cast hh
  intro j
  have hh := hn (some (j,true))
  rw [rates] at hh
  exact_mod_cast hh

lemma round_below (ht : Inside t) (hk : 1 ≤ k) : loc (roundLevel ht hk).val ≤ t := by
  intro i
  exact (round_interval ht hk i).2.trans ((div_le_self (lesser_nonneg ht i) hk).trans (lesser_le _ _))

lemma round_above (ht : Inside t) (hk : 1 ≤ k) (hξ : 0 < ξ) (he : 0 ≤ E)
    (hl : ∀ i, ξ ≤ t i) (hd : ∀ i, t i - lesser t i ≤ E) (i : g.Axis) :
    (1/k - (E + g.h)/ξ)*t i ≤ loc (roundLevel ht hk).val i := by
  have e := div_le_self (sub_nonneg.mpr (lesser_le t i)) hk
  rw [sub_div] at e
  have ep := mul_le_mul_of_nonneg_left (hl i) (div_nonneg (add_nonneg he g.h_pos.le) hξ.le)
  rw [div_mul_cancel₀ _ hξ.ne'] at ep
  rw [sub_mul,one_div,inv_mul_eq_div]
  linarith only [ep,e,hd i,(round_interval ht hk i).1]

lemma Feas.near (hy : g.Feas y) (ht : Inside t) (hk : 1 ≤ k) (hξ : 0 < ξ) (he : 0 ≤ E)
    (hl : ∀ i, ξ ≤ t i) (hd : ∀ i, t i - lesser t i ≤ E)
    (hr : ∀ i, lesser t i ≤ k * g.rates i) :
    table y false t ≤ k * y g.obj + k * ((E + g.h)/ξ) * table y false t := by
  let w := 1/k - (E + g.h)/ξ
  have hw : w < 1 := sub_lt_self _ (div_pos (add_pos_of_nonneg_of_pos he g.h_pos) hξ)
    |>.trans_le (div_le_self zero_le_one hk)
  have hm : 0 < k := by linarith
  have he' : w * table y false t ≤ y g.obj := by
    by_cases hw' : 0 ≤ w
    · have h₁ := hy.down false ht (sub_pos.mpr hw) (sub_le_self _ hw') (round_below ht hk)
        (by
          intro i
          rw [sub_sub_cancel]
          exact round_above ht hk hξ he hl hd i)
      rw [sub_sub_cancel, table, interp_node] at h₁
      exact h₁.trans (hy.score (round_candidate ht hk hr))
    exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hw')
      (hy.interp_U_nonneg false ht)).trans (g.priority hy.2)
  have hh := mul_le_mul_of_nonneg_left he' hm.le
  rw [← mul_assoc,show k*w = 1-k*((E+g.h)/ξ) by
    unfold w; rw [mul_sub,mul_div_cancel₀ _ hm.ne']] at hh
  linarith only [hh]

lemma Feas.near_uniform (hy : g.Feas y) (hy' : y g.obj ≤ 1)
    (ht : Inside t) (hk : 1 ≤ k) (hξ : 0 < ξ) (he : 0 ≤ E)
    (hl : ∀ i, ξ ≤ t i) (hd : ∀ i, t i - lesser t i ≤ E)
    (hr : ∀ i, lesser t i ≤ k * g.rates i) (ha : 1 ≤ A) (hb : t none ≤ A) :
    table y false t ≤ k * y g.obj +
      (k * (1+A) / (ξ * (g.minRate : ℝ)^2)) * (E + g.h) := by
  have hp : 0 ≤ k := by linarith
  have hg := (hy.growth ht ha hb).trans
    (div_le_div_of_nonneg_right (mul_le_of_le_one_right (by linarith) hy')
      (sq_nonneg (g.minRate : ℝ)))
  refine (hy.near ht hk hξ he hl hd hr).trans (add_le_add le_rfl ?_)
  refine (mul_le_mul_of_nonneg_left hg (mul_nonneg hp
    (div_nonneg (add_nonneg he g.h_pos.le) hξ.le))).trans_eq ?_
  ring

end Tight.FiniteLP.Mesh

#print axioms Tight.FiniteLP.Mesh.round_candidate
#print axioms Tight.FiniteLP.Mesh.Feas.near_uniform
