import CertMax

namespace Tight.Search
open Certificate Repair Filter Set

abbrev UpperCode := Σ n : ℕ, (Fin n → ℚ) × Expr (Fin n) × ℕ

variable {n r : ℕ} {q : Fin n → ℚ} {p : Expr (Fin n)} {u : ℚ}

def ValidQ (q : Fin n → ℚ) : Prop := ∀ i, 0 < q i ∧ q i < 1

instance (q : Fin n → ℚ) : Decidable (ValidQ q) := by unfold ValidQ; infer_instance

lemma ValidQ.real (h : ValidQ q) : Good q := fun i => by exact_mod_cast h i

def testUpper (q : Fin n → ℚ) (p : Expr (Fin n)) (r : ℕ) : Option ℚ :=
  if 0 < n ∧ ValidQ q ∧ (Expr.repair q p).checks r then
    some ((Expr.repair q p).upper q r)
  else none

def decodeUpper (a : UpperCode) := testUpper a.2.1 a.2.2.1 a.2.2.2

lemma test_sound (h : testUpper q p r = some u) : C ≤ (u:ℝ) := by
  unfold testUpper at h
  split at h
  · rename_i ht
    obtain ⟨hn,hq,hc⟩ := ht
    cases h
    haveI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
    let P := Expr.repair q p
    obtain ⟨hp,hh⟩ := P.checks_sound hc
    let J : Strict (Fin n) := ⟨q,P.sem,P.rational,hq,hp,hh,fun i w _ => Expr.balance_all q p i w⟩
    obtain ⟨w,hw,hs⟩ := max_score J
    exact (glb.1 hs).trans (P.diag_upper hq.real hc hw)
  contradiction

theorem upper_sound {a : UpperCode} (h : decodeUpper a = some u) : C ≤ (u:ℝ) :=
  test_sound h

lemma upper_from_score {v b : ℝ} (hv : v ∈ scores) (hb : v < b) :
    ∃ a : UpperCode, ∃ u : ℚ, decodeUpper a = some u ∧ (u:ℝ) < b := by
  obtain ⟨n,hn,J,hs⟩ := finite_score hv
  obtain ⟨p,hp⟩ := Expr.represent J.rational
  let P := Expr.repair J.q p
  have hq : ValidQ J.q := J.density
  have he : P.sem = R J.q J.J := by unfold P; rw [Expr.repair_sem,hp]
  have hv' : EqOn P.sem J.J (cube (Fin n)) := he.symm ▸ Expr.strict_fixed J
  have hpos (x) (hx : x ∈ cube (Fin n)) : 0 < P.sem x := by
    rw [hv' hx]
    exact J.pos x hx
  have hess : ∀ i j x, x ∈ cube (Fin n) → partialAt (partialAt P.sem i) j x < 0 := by
    rw [he]
    exact Expr.strict_hessian J
  have hdiag (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ (J.q i:ℝ)) :
      P.sem (w,w)/P.sem (1,0) ≤ v := by
    rw [hv' (diag_cube hq.real hw),hv' corner_mem]
    exact hs w hw
  obtain ⟨r,hr,hu⟩ := ((P.checks_eventually hpos hess).and
    (P.upper_eventually hq.real (hpos _ corner_mem) hb hdiag)).exists
  refine ⟨⟨n,J.q,p,r⟩,P.upper J.q r,?_,hu⟩
  change testUpper J.q p r = _
  rw [testUpper,if_pos (show 0 < n ∧ ValidQ J.q ∧ (Expr.repair J.q p).checks r from ⟨hn,hq,hr⟩)]

theorem upper_near {b : ℝ} (hb : C < b) :
    ∃ a : UpperCode, ∃ u : ℚ, decodeUpper a = some u ∧ (u:ℝ) < b := by
  obtain ⟨v,hv,h⟩ := Grid.below glb hb
  exact upper_from_score hv h

end Tight.Search
#print axioms Tight.Search.upper_sound
#print axioms Tight.Search.upper_near
