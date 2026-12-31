import FiniteGrid
import Mathlib.Data.List.MinMax

/-! 逐列消元。当前行由它在初始各行上的非负有理乘子表示。 -/
namespace Tight.FiniteLP.FM
variable {R V : Type} [Fintype R] (A : R → Form V)

def col (u : Form R) (i : V) : ℚ := ∑ r, u r * A r i

def combine (i : V) (u v : Form R) : Form R :=
  fun r => col A u i * v r - col A v i * u r

lemma col_combine (i : V) (u v : Form R) (j : V) :
    col A (combine A i u v) j = col A u i * col A v j - col A v i * col A u j := by
  simp only [col,combine,sub_mul,Finset.sum_sub_distrib,Finset.mul_sum,mul_assoc]

def pos (i : V) (s : List (Form R)) := s.filter fun u => decide (0 < col A u i)
def neg (i : V) (s : List (Form R)) := s.filter fun u => decide (col A u i < 0)

def project (i : V) (s : List (Form R)) : List (Form R) :=
  s.filter (fun u => decide (col A u i = 0)) ++
  (pos A i s).flatMap fun u => (neg A i s).map (combine A i u)

lemma mem_project {i : V} {s : List (Form R)} {w : Form R} :
    w ∈ project A i s ↔ (w ∈ s ∧ col A w i = 0) ∨
      ∃ u, (u ∈ s ∧ 0 < col A u i) ∧ ∃ v, (v ∈ s ∧ col A v i < 0) ∧ combine A i u v = w := by
  simp only [project,pos,neg,List.mem_append,List.mem_filter,decide_eq_true_eq,
    List.mem_flatMap,List.mem_map]

def elim : List V → List (Form R) → List (Form R)
  | [], s => s
  | i :: is, s => elim is (project A i s)

lemma certificate {is : List V} {s : List (Form R)}
    (h : ∀ u ∈ s, ∀ r, 0 ≤ u r) {w} (hw : w ∈ elim A is s) :
    (∀ r, 0 ≤ w r) ∧ (∀ i ∈ is, col A w i = 0) ∧
    ∀ j, (∀ u ∈ s, col A u j = 0) → col A w j = 0 := by
  induction is generalizing s with
  | nil => exact ⟨h w hw, by simp, fun _ e => e w hw⟩
  | cons i is ih =>
    have nn : ∀ u ∈ project A i s, ∀ r, 0 ≤ u r := by
      intro u hu r
      rcases (mem_project A).mp hu with ⟨hu,_⟩ | ⟨v,⟨hv,hp⟩,z,⟨hz,hn⟩,rfl⟩
      · exact h u hu r
      exact sub_nonneg.mpr ((mul_nonpos_of_nonpos_of_nonneg hn.le (h v hv r)).trans
        (mul_nonneg hp.le (h z hz r)))
    obtain ⟨hn,hz,keep⟩ := ih nn hw
    refine ⟨hn, ?_, ?_⟩
    · intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · apply keep
        intro u hu
        rcases (mem_project A).mp hu with ⟨_,h0⟩ | ⟨v,_,z,_,rfl⟩
        · exact h0
        rw [col_combine, mul_comm,sub_self]
      exact hz j hj
    intro j e
    apply keep
    intro u hu
    rcases (mem_project A).mp hu with ⟨hu,_⟩ | ⟨v,⟨hv,_⟩,z,⟨hz,_⟩,rfl⟩
    · exact e u hu
    rw [col_combine,e v hv,e z hz,mul_zero,mul_zero,sub_self]

variable [Fintype V]

def val (x : Form V) (u : Form R) : ℚ := ∑ i, col A u i * x i
def Sat (s : List (Form R)) (x : Form V) : Prop := ∀ u ∈ s, 0 ≤ val A x u

lemma val_combine (i : V) (x : Form V) (u v : Form R) :
    val A x (combine A i u v) = col A u i * val A x v - col A v i * val A x u := by
  simp only [val,col_combine,sub_mul,Finset.sum_sub_distrib,Finset.mul_sum,mul_assoc]

lemma project_sat {s : List (Form R)} {x : Form V} (h : Sat A s x) (i : V) :
    Sat A (project A i s) x := by
  intro u hu
  rcases (mem_project A).mp hu with ⟨hu,_⟩ | ⟨v,⟨hv,hp⟩,z,⟨hz,hn⟩,rfl⟩
  · exact h u hu
  rw [val_combine]
  exact sub_nonneg.mpr ((mul_nonpos_of_nonpos_of_nonneg hn.le (h v hv)).trans
    (mul_nonneg hp.le (h z hz)))

lemma elim_sat {s : List (Form R)} {x : Form V} (h : Sat A s x) (is : List V) :
    Sat A (elim A is s) x := by
  induction is generalizing s with
  | nil => exact h
  | cons i is ih => exact ih (project_sat A h i)

def bound (i : V) (x : Form V) (u : Form R) := -val A x u / col A u i

def lower (i : V) (s : List (Form R)) (x : Form V) :=
  (pos A i s).argmax (bound A i x)

def raiseBy (i : V) (s : List (Form R)) (x : Form V) : ℚ :=
  match lower A i s x with
  | some u => bound A i x u
  | none => match (neg A i s).argmin (bound A i x) with
    | some v => bound A i x v
    | none => 0

lemma raise_spec {s : List (Form R)} {x : Form V} {i : V}
    (h : Sat A (project A i s) x) {u} (hu : u ∈ s) :
    0 ≤ val A x u + raiseBy A i s x * col A u i := by
  rcases lt_trichotomy 0 (col A u i) with hp | h0 | hn
  · have hm : u ∈ pos A i s := by simp [pos,hu,hp]
    apply neg_le_iff_add_nonneg'.mp
    apply (div_le_iff₀ hp).mp
    unfold raiseBy
    cases e : lower A i s x with
    | none => rw [List.argmax_eq_none.mp e] at hm; contradiction
    | some v => exact List.le_of_mem_argmax hm e
  · rw [← h0,mul_zero,add_zero]
    exact h u ((mem_project A).mpr (.inl ⟨hu,h0.symm⟩))
  · apply neg_le_iff_add_nonneg'.mp
    apply (le_div_iff_of_neg hn).mp
    change raiseBy A i s x ≤ bound A i x u
    unfold raiseBy
    cases e : lower A i s x with
    | none =>
      have hm : u ∈ neg A i s := by simp [neg,hu,hn]
      cases e' : (neg A i s).argmin (bound A i x) with
      | none => rw [List.argmin_eq_none.mp e'] at hm; contradiction
      | some v => exact List.le_of_mem_argmin hm e'
    | some v =>
      have hv : v ∈ pos A i s := List.argmax_mem e
      obtain ⟨hv,hp⟩ := (show v ∈ s ∧ 0 < col A v i by simpa [pos] using hv)
      have hh := h _ ((mem_project A).mpr (.inr ⟨v,⟨hv,hp⟩,u,⟨hu,hn⟩,rfl⟩))
      rw [val_combine] at hh
      change -val A x v / col A v i ≤ -val A x u / col A u i
      rw [div_le_iff₀ hp, div_mul_eq_mul_div, le_div_iff_of_neg hn]
      linarith only [hh]

variable [DecidableEq V]

def shift (x : Form V) (i : V) (a : ℚ) : Form V :=
  fun j => x j + if i = j then a else 0

lemma val_shift (x : Form V) (i : V) (a : ℚ) (u : Form R) :
    val A (shift x i a) u = val A x u + a * col A u i := by
  simp [val,shift,mul_add,Finset.sum_add_distrib,mul_ite,mul_comm a]

def back : List V → List (Form R) → Form V → Form V
  | [], _, x => x
  | i :: is, s, x =>
    let z := back is (project A i s) x
    shift z i (raiseBy A i s z)

lemma back_spec {is : List V} {s : List (Form R)} {x : Form V} (h : Sat A (elim A is s) x) :
    Sat A s (back A is s x) ∧ ∀ j, j ∉ is → back A is s x j = x j := by
  induction is generalizing s with
  | nil => exact ⟨h,fun _ _ => rfl⟩
  | cons i is ih =>
    obtain ⟨hs,he⟩ := ih (s := project A i s) h
    rw [back]
    constructor
    · intro u hu
      rw [val_shift]
      exact raise_spec A hs hu
    · intro j hj
      simp only [List.mem_cons,not_or] at hj
      simp [shift,Ne.symm hj.1,he j hj.2]

end Tight.FiniteLP.FM

#print axioms Tight.FiniteLP.FM.certificate
#print axioms Tight.FiniteLP.FM.back_spec
