import GridKernel

/-! 带参数的平均，一阶求导换序。只用参数附近的统一紧支撑。 -/
noncomputable section
namespace Tight.Kernel
open MeasureTheory Filter Set Topology
variable {ι : Type} [Fintype ι] {c : Vec ι} {r : ℝ}

lemma integral_deriv {F D : ℝ → Vec ι → ℝ}
    (hf : Continuous (fun p : ℝ × Vec ι => F p.1 p.2))
    (hd : Continuous (fun p : ℝ × Vec ι => D p.1 p.2))
    (he : ∀ t v, HasDerivAt (fun s => F s v) (D t v) t)
    {S : Set (Vec ι)} (hc : IsCompact S) (a : ℝ)
    (hz : ∀ t ∈ Icc (a-1) (a+1), ∀ v ∉ S, F t v = 0 ∧ D t v = 0) :
    HasDerivAt (fun t => ∫ v, F t v) (∫ v, D a v) a := by
  have h₁ (t) : Continuous (F t) := hf.comp (continuous_const.prodMk continuous_id)
  have h₂ (t) : Continuous (D t) := hd.comp (continuous_const.prodMk continuous_id)
  let I := Icc (a-1) (a+1)
  have hi : I ∈ 𝓝 a := Icc_mem_nhds (by linarith) (by linarith)
  have h0 : a ∈ I := mem_of_mem_nhds hi
  obtain ⟨M,hM⟩ := ((isCompact_Icc (a := a-1) (b := a+1)).prod hc).exists_bound_of_continuousOn
    hd.continuousOn
  let bound := S.indicator (fun _ => M)
  have hb : Integrable bound volume :=
    (integrable_indicator_iff hc.measurableSet).mpr (integrableOn_const hc.measure_lt_top.ne)
  have hu (v : Vec ι) (t) (ht : t ∈ I) : ‖D t v‖ ≤ bound v := by
    by_cases hv : v ∈ S
    · rw [show bound v = M from indicator_of_mem hv _]
      exact hM (t,v) ⟨ht,hv⟩
    rw [(hz t ht v hv).2, norm_zero,show bound v = 0 from indicator_of_notMem hv _]
  have hf0 : Integrable (F a) volume := (h₁ a).integrable_of_hasCompactSupport
    (exists_compact_iff_hasCompactSupport.mp ⟨S,hc,fun v hv => (hz a h0 v hv).1⟩)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := D) hi
    (Eventually.of_forall fun t => (h₁ t).aestronglyMeasurable)
    hf0 (h₂ a).aestronglyMeasurable (Eventually.of_forall hu) hb
    (Eventually.of_forall fun v t _ => he t v)).2

lemma mean_deriv (c : Vec ι) (hr : 0 < r) {F D : ℝ → Vec ι → ℝ}
    (hf : Continuous (fun p : ℝ × Vec ι => F p.1 p.2))
    (hd : Continuous (fun p : ℝ × Vec ι => D p.1 p.2))
    (he : ∀ t v, HasDerivAt (fun s => F s v) (D t v) t) (a : ℝ) :
    HasDerivAt (fun t => mean c r (F t)) (mean c r (D a)) a := by
  obtain ⟨S,hc,hz⟩ := exists_compact_iff_hasCompactSupport.mpr (compact c hr)
  have hk := (smooth c r).continuous.comp (continuous_snd (X := ℝ))
  exact integral_deriv (F := fun t v => density c r v * F t v)
    (D := fun t v => density c r v * D t v) (hk.mul hf) (hk.mul hd)
    (fun t v => (he t v).const_mul _) hc a (fun t _ v hv => by simp [hz v hv])

lemma mean_sub {F G : Vec ι → ℝ} (c : Vec ι) (hr : 0 < r) (hf : Continuous F) (hg : Continuous G) :
    mean c r (fun v => F v - G v) = mean c r F - mean c r G := by
  simp only [mean,mul_sub,integral_sub (weighted c hr hf) (weighted c hr hg)]

lemma mean_mul (c : Vec ι) (r a : ℝ) (F : Vec ι → ℝ) :
    mean c r (fun v => a * F v) = a * mean c r F := by
  unfold mean
  simp_rw [mul_left_comm _ a,integral_const_mul]

end Tight.Kernel
#print axioms Tight.Kernel.integral_deriv
#print axioms Tight.Kernel.mean_deriv
