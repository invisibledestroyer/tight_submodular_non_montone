import LiftPrimitive
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

noncomputable section
namespace Tight.Repair
open Certificate Set
open scoped Topology
variable {I : Type} [Fintype I] [DecidableEq I]

abbrev OnCube (I : Type) := C(↥(cube I), ℝ)

/-- Restrictions of rational polynomials, before taking the uniform closure. -/
def rationalRing (I : Type) : Subring (OnCube I) where
  carrier := {h | ∃ f : E I → ℝ, RatPoly f ∧ ∀ x : ↥(cube I), h x = f x}
  zero_mem' := ⟨_, RatPoly.rational 0, fun _ => by simp⟩
  one_mem' := ⟨_, RatPoly.rational 1, fun _ => by simp⟩
  add_mem' := by
    rintro u v ⟨f,hf,hu⟩ ⟨g,hg,hv⟩
    exact ⟨_,hf.add hg,fun x => by simp [hu,hv]⟩
  neg_mem' := by
    rintro u ⟨f,hf,hu⟩
    exact ⟨_,(RatPoly.rational 0).sub hf,fun x => by simp [hu]⟩
  mul_mem' := by
    rintro u v ⟨f,hf,hu⟩ ⟨g,hg,hv⟩
    exact ⟨_,hf.mul hg,fun x => by simp [hu,hv]⟩

lemma const_closure (I : Type) [Fintype I] (r : ℝ) :
    algebraMap ℝ (OnCube I) r ∈ (rationalRing I).topologicalClosure := by
  change _ ∈ closure (rationalRing I : Set (OnCube I))
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (show r - ε < r by linarith)
  refine ⟨ContinuousMap.const _ (q : ℝ), ⟨_, RatPoly.rational q,fun x => rfl⟩, ?_⟩
  rw [ContinuousMap.dist_lt_iff hε]
  intro x
  change dist r (q:ℝ) < ε
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith

def closedPolys (I : Type) [Fintype I] : Subalgebra ℝ (OnCube I) where
  toSubsemiring := (rationalRing I).topologicalClosure.toSubsemiring
  algebraMap_mem' := const_closure I

lemma separates (I : Type) [Fintype I] [DecidableEq I] : (closedPolys I).SeparatesPoints := by
  intro x y hxy
  have h : ∃ i : A I, coord i (x : E I) ≠ coord i (y : E I) := by
    by_contra! hn
    exact hxy (Subtype.ext (Prod.ext (funext fun i => hn (.inl i)) (funext fun i => hn (.inr i))))
  obtain ⟨i,hi⟩ := h
  let f : OnCube I := ⟨fun z => coord i z,
    (Polynomial.continuous_poly (rat_coord i)).comp continuous_subtype_val⟩
  have hm : f ∈ rationalRing I := ⟨_, rat_coord i, fun _ => rfl⟩
  have hc : f ∈ closedPolys I := subset_closure (s := (rationalRing I : Set (OnCube I))) hm
  exact ⟨_,⟨f,hc,rfl⟩,hi⟩

theorem uniform_poly {f : E I → ℝ} (hf : Continuous f) {ε : ℝ} (he : 0 < ε) :
    ∃ P : E I → ℝ, RatPoly P ∧ ∀ x ∈ cube I, |P x - f x| ≤ ε := by
  let u : OnCube I := ⟨fun x => f x,hf.comp continuous_subtype_val⟩
  have ha := ContinuousMap.continuousMap_mem_subalgebra_closure_of_separatesPoints
    (closedPolys I) (separates I) u
  change u ∈ closure (closure (rationalRing I : Set (OnCube I))) at ha
  rw [closure_closure,Metric.mem_closure_iff] at ha
  obtain ⟨v,⟨P,hP,hv⟩,hd⟩ := ha ε he
  rw [dist_comm,ContinuousMap.dist_lt_iff he] at hd
  refine ⟨P,hP,fun x hx => ?_⟩
  have h := hd ⟨x,hx⟩
  rw [hv,Real.dist_eq] at h
  exact h.le

#print axioms uniform_poly
end Tight.Repair
