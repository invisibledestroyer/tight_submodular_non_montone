import PackProposal
import ProductGrad

/-! Expected multilinear value under one successful merge step. -/
noncomputable section
namespace Tight.Packing
open Tight.Sampling Tight.Compare
variable {I : Type} [DecidableEq I] {A B C D : Finset I} {a b : ℝ}
    {l : List I} {f : Finset I → ℝ} {i j : I} {w : I → ℝ}

def pair (w : I → ℝ) (a b : ℝ) (A B : Finset I) (e : I) :=
  w e + a * vertex A e + b * vertex B e

lemma pair_comm (w : I → ℝ) (a b : ℝ) (A B : Finset I) :
    pair w a b A B = pair w b a B A := by
  funext e
  exact add_right_comm _ _ _

lemma pair_drop (w : I → ℝ) (a b : ℝ) (ha : i ∈ A) (hb : i ∉ B) :
    pair w a b (A.erase i) B =
      Function.update (pair w a b A B) i (pair w a b A B i - a) ∧
    pair w a b A (insert i B) =
      Function.update (pair w a b A B) i (pair w a b A B i + b) := by
  constructor <;> funext e
  all_goals
    by_cases he : e = i
    · subst e
      simp [pair,vertex,ha,hb]
    simp [pair,vertex,he]

lemma drop_mean (hl : Full l) (ha : 0 < a) (hb : 0 < b)
    (hia : i ∈ A) (hib : i ∉ B) :
    draw l (pair w a b A B) f =
    b / (a+b) * draw l (pair w a b (A.erase i) B) f +
    a / (a+b) * draw l (pair w a b A (insert i B)) f := by
  obtain ⟨h₁,h₂⟩ := pair_drop w a b hia hib
  rw [h₁,h₂]
  let z := pair w a b A B
  rw [sub_eq_iff_eq_add.mp (draw_affine hl f z i (z i-a)),
    sub_eq_iff_eq_add.mp (draw_affine hl f z i (z i+b))]
  have hh := add_pos ha hb
  field_simp
  ring

lemma pair_swap (w : I → ℝ) (a b : ℝ) (hia : i ∈ A) (hib : i ∉ B)
    (hja : j ∉ A) (hjb : j ∈ B) :
    pair w a b (insert j (A.erase i)) B = shift (pair w a b A B) i j a ∧
    pair w a b A (insert i (B.erase j)) = shift (pair w a b A B) i j (-b) := by
  have hne : i ≠ j := by rintro rfl; contradiction
  constructor <;> funext e
  all_goals
    by_cases he : e = i
    · subst e
      simp [pair,vertex,shift,hne,hia,hib]
    by_cases he' : e = j
    · subst e
      simp [pair,vertex,shift,hne.symm,hja,hjb]
      <;> ring
    simp [pair,vertex,shift,he,he']

theorem Change.value (h : Change A B C D) (hl : Full l) (hf : Submodular f)
    (ha : 0 < a) (hb : 0 < b) (hz : ProbVec (pair w a b A B)) :
    draw l (pair w a b A B) f ≤
      b / (a+b) * draw l (pair w a b C B) f +
      a / (a+b) * draw l (pair w a b A D) f := by
  cases h with
  | drop i hia hib => exact (drop_mean hl ha hb hia hib).le
  | gain i hia hib =>
    rw [pair_comm w a b A B,pair_comm w a b (insert i A),pair_comm w a b A,
      add_comm a b,add_comm (_ * _) (_ * _)]
    exact (drop_mean hl hb ha hib hia).le
  | swap i j hia hib hja hjb =>
    have hne : i ≠ j := by rintro rfl; contradiction
    obtain ⟨he,he'⟩ := pair_swap w a b hia hib hja hjb
    rw [he,he']
    exact exchange hf hl.1 (hl.2 i) (hl.2 j) hne hz ha hb

end Tight.Packing
#print axioms Tight.Packing.Change.value
