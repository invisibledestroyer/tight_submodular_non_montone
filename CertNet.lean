import CertBound
import Mathlib.Logic.Encodable.Pi

namespace Tight.Search
open Hardness Repair Set

abbrev Digit (r : ℕ) := Fin (r+1)
abbrev Net (n r : ℕ) := Fin n → Digit r
variable {n r : ℕ}

def value (a : Digit r) : ℚ := (a.val:ℚ)/r
def node (a b : Net n r) : QPair (Fin n) := (value ∘ a,value ∘ b)
def diagPt (q : Fin n → ℚ) (a : Net n r) (i : Fin n) := min (q i) (value (a i))

lemma value_range (hr : 0 < r) (a : Digit r) : 0 ≤ value a ∧ value a ≤ 1 := by
  have h : a.val ≤ r := Nat.le_of_lt_succ a.isLt
  exact ⟨by unfold value; positivity,(div_le_one (by positivity : (0:ℚ) < r)).mpr
    (by exact_mod_cast h)⟩

lemma node_mem (hr : 0 < r) (a b : Net n r) : realPair (node a b) ∈ cube (Fin n) := by
  have h (v : Digit r) : (0:ℝ) ≤ value v ∧ (value v : ℝ) ≤ 1 := by
    exact_mod_cast value_range hr v
  exact ⟨⟨fun i => (h (a i)).1,fun i => (h (b i)).1⟩,
    ⟨fun i => (h (a i)).2,fun i => (h (b i)).2⟩⟩

lemma value_approx (hr : 0 < r) {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) :
    ∃ a : Digit r, (value a:ℝ) ≤ x ∧ x - (value a:ℝ) ≤ 1/(r:ℝ) := by
  have hp : (0:ℝ) < r := by positivity
  have hh := mul_le_of_le_one_left hp.le hu
  have hf := Nat.floor_le (mul_nonneg hx hp.le)
  have hm : ⌊x*(r:ℝ)⌋₊ ≤ r := by exact_mod_cast hf.trans hh
  refine ⟨⟨_,Nat.lt_succ_of_le hm⟩,?_⟩
  simp only [value,Rat.cast_div,Rat.cast_natCast]
  refine ⟨(div_le_iff₀ hp).mpr hf,?_⟩
  rw [sub_le_iff_le_add,← add_div,le_div_iff₀ hp]
  linarith only [Nat.lt_floor_add_one (x*(r:ℝ))]

lemma net_approx (hr : 0 < r) {w : Fin n → ℝ} (hw : w ∈ Icc 0 1) :
    ∃ a : Net n r, ∀ i, (value (a i):ℝ) ≤ w i ∧ |w i - (value (a i):ℝ)| ≤ 1/(r:ℝ) := by
  choose a ha using fun i => value_approx hr (show 0 ≤ w i from hw.1 i) (hw.2 i)
  exact ⟨a, fun i => ⟨(ha i).1,by rw [abs_of_nonneg (sub_nonneg.mpr (ha i).1)]; exact (ha i).2⟩⟩

lemma cube_net (hr : 0 < r) {x : Pair (Fin n)} (hx : x ∈ cube (Fin n)) :
    ∃ a b : Net n r, Near x (realPair (node a b)) (1/(r:ℝ)) := by
  obtain ⟨a,ha⟩ := net_approx hr (w := x.1) ⟨hx.1.1,hx.2.1⟩
  obtain ⟨b,hb⟩ := net_approx hr (w := x.2) ⟨hx.1.2,hx.2.2⟩
  exact ⟨a,b,fun i => (ha i).2,fun i => (hb i).2⟩

lemma diag_mem {q : Fin n → ℚ} (hq : Good q) (hr : 0 < r) (a : Net n r) (i : Fin n) :
    (0:ℝ) ≤ diagPt q a i ∧ (diagPt q a i:ℝ) ≤ q i := by
  rw [diagPt,Rat.cast_min]
  have h : (0:ℝ) ≤ value (a i) := by exact_mod_cast (value_range hr (a i)).1
  exact ⟨le_min (hq i).1.le h,min_le_left _ _⟩

lemma diag_net {q : Fin n → ℚ} (hq : Good q) (hr : 0 < r) {w : Fin n → ℝ}
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ (q i:ℝ)) :
    ∃ a : Net n r, Near (w,w) (realPair (diagPt q a,diagPt q a)) (1/(r:ℝ)) := by
  obtain ⟨a,ha⟩ := net_approx hr (w := w)
    ⟨fun i => (hw i).1,fun i => (hw i).2.trans (hq i).2.le⟩
  have h (i) : |w i - (diagPt q a i:ℝ)| ≤ 1/(r:ℝ) := by
    rw [diagPt,Rat.cast_min,min_eq_right ((ha i).1.trans (hw i).2)]
    exact (ha i).2
  exact ⟨a,h,h⟩

end Tight.Search
#print axioms Tight.Search.cube_net
#print axioms Tight.Search.diag_net
