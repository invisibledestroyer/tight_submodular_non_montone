import DetIndependentLaw

namespace Tight.FiniteLP.Stage
open Finset Tight.Sampling Tight.ThresholdLaw
variable (s : Stage) {n : ℕ} (u : Point (Fin n))

/-- Include ordinary and boosted levels in the same denominator. -/
def levelDen : ℕ :=
  ∏ j : Fin (s.g.m+1) × Bool, (s.nodeLevel j.1 j.2).den

lemma levelDen_pos : 0 < s.levelDen := prod_pos (fun _ _ => Rat.den_pos _)

abbrev Tapes (n : ℕ) := Fin n → Fin s.levelDen

lemma tapes_size : Fintype.card (s.Tapes n) = s.levelDen^n := by
  simp [Tapes]

lemma nodeLevels_discrete {x : Fin n → ℝ} (hx : s.nodeAllowed u x) (i : Fin n) :
    Level s.levelDen (x i) := by
  have h := hx i
  split at h
  · obtain ⟨k,b,he⟩ := h
    obtain ⟨hl,hu⟩ := s.nodeLevel_range k b
    have ha := s.a_range.1
    have hd : (s.nodeLevel k b).den ∣ s.levelDen :=
      dvd_prod_of_mem (fun j : Fin (s.g.m+1) × Bool =>
        (s.nodeLevel j.1 j.2).den) (mem_univ (k,b))
    obtain ⟨r,_,hr,eq⟩ := Tight.Certificate.count_of_ratio (s.nodeLevel k b)
      (by linarith only [ha,hl]) (by linarith only [ha,hu]) s.levelDen_pos hd
    exact ⟨r,hr.le,he.trans eq.symm⟩
  exact ⟨0,Nat.zero_le _,by simp [h]⟩

lemma tapes_law {x : Fin n → ℝ} (hx : s.nodeAllowed u x) :
    ProductLaw (fun o : s.Tapes n => (ThresholdLaw.weight o:ℝ)) (pick x) (List.finRange n) x :=
  law s.levelDen_pos (s.nodeLevels_discrete u hx)

lemma tapes_approx {x : Fin n → ℝ} (hx : s.nodeAllowed u x) :
    s.ArmApprox (fun o : s.Tapes n => (ThresholdLaw.weight o:ℝ)) pick x := by
  intro g _ hg
  rw [← s.tapes_law u hx g]
  have hh : (0:ℝ) ≤ s.ζ := by exact_mod_cast s.ζ_pos.le
  exact ⟨mul_le_of_le_one_left
    (sum_nonneg fun o _ => mul_nonneg
      (show (0:ℝ) ≤ ThresholdLaw.weight o by exact_mod_cast ThresholdLaw.weight_nn o) (hg _))
    (sub_le_self _ hh),le_rfl⟩

/-- All vectors share one fixed finite tape. The sampler is uniform,
and each tape is used deterministically in the enumeration. -/
noncomputable def independentCoupled : s.Coupled u (s.Tapes n) where
  w := ThresholdLaw.weight
  Y := pick
  nonneg := ThresholdLaw.weight_nn
  total := ThresholdLaw.weight_total s.levelDen_pos
  nested := fun _ _ _ _ o i => nested o i
  mean := fun _ hx => mean s.levelDen_pos (s.nodeLevels_discrete u hx)
  approx := fun _ hx => s.tapes_approx u hx

theorem independent_assoc (X : s.g.Diag) :
    s.DenseAssociated u X (s.independentCoupled u) :=
  associated s.levelDen_pos (s.nodeLevels_discrete u (s.nodeRate_allowed u ∅ X.val))
    (s.nodeRate_prob u ∅ X.val)

lemma independent_pickQ (x : Fin n → ℚ) (o : s.Tapes n) :
    (s.independentCoupled u).Y (fun i => (x i:ℝ)) o = pickQ x o :=
  (pickQ_eq x o).symm

end Tight.FiniteLP.Stage
#print axioms Tight.FiniteLP.Stage.independentCoupled
#print axioms Tight.FiniteLP.Stage.independent_assoc
#print axioms Tight.FiniteLP.Stage.tapes_size
#print axioms Tight.FiniteLP.Stage.independent_pickQ
