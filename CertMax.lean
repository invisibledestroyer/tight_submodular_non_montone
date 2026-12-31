import CertPositive

namespace Tight.Search
open Filter Set Certificate Hardness Repair
variable {n r : ℕ} {q : Fin n → ℚ}

lemma corner_mem : ((1,0) : Pair (Fin n)) ∈ cube (Fin n) :=
  ⟨⟨zero_le_one,le_rfl⟩,⟨le_rfl,zero_le_one⟩⟩

lemma diag_cube (hq : Good q) {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i ∧ w i ≤ (q i:ℝ)) :
    (w,w) ∈ cube (Fin n) := by
  have h₁ : 0 ≤ w := fun i => (hw i).1
  have h₂ : w ≤ 1 := fun i => (hw i).2.trans (hq i).2.le
  exact ⟨⟨h₁,h₁⟩,⟨h₂,h₂⟩⟩

namespace Expr
variable (p : Expr (Fin n))

def peak (q : Fin n → ℚ) (r : ℕ) : ℚ :=
  Finset.univ.sup' (show (Finset.univ : Finset (Net n r)).Nonempty from
    ⟨fun _ => 0,Finset.mem_univ _⟩) (fun a => p.eval (diagPt q a,diagPt q a))

def upper (q : Fin n → ℚ) (r : ℕ) : ℚ := (p.peak q r + p.err r)/p.eval (1,0)

lemma upper_cast (q : Fin n → ℚ) (r : ℕ) :
    (p.upper q r:ℝ) = ((p.peak q r:ℝ) + p.err r)/p.sem (1,0) := by
  rw [upper,Rat.cast_div,Rat.cast_add,eval_cast]
  simp [realPair]
  rfl

lemma diag_upper (hq : Good q) (h : p.checks r) {w : Fin n → ℝ}
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ (q i:ℝ)) :
    p.sem (w,w) / p.sem (1,0) ≤ (p.upper q r:ℝ) := by
  have hwit := (p.checks_sound h).1 _ corner_mem
  rw [upper_cast]
  apply div_le_div_of_nonneg_right _ hwit.le
  obtain ⟨a,ha⟩ := diag_net hq h.1 hw
  have hy : realPair (diagPt q a,diagPt q a) ∈ cube (Fin n) :=
    diag_cube hq (diag_mem hq h.1 a)
  have he := (abs_le.mp (p.lip (diag_cube hq hw) hy (by positivity) ha)).2
  have hmax : p.eval (diagPt q a,diagPt q a) ≤ p.peak q r :=
    Finset.le_sup' (fun b => p.eval (diagPt q b,diagPt q b)) (Finset.mem_univ a)
  have hmax' : (p.eval (diagPt q a,diagPt q a):ℝ) ≤ p.peak q r := by exact_mod_cast hmax
  rw [eval_cast] at hmax'
  rw [err_cast]
  linarith only [he,hmax']

lemma upper_eventually (hq : Good q) (hwit : 0 < p.sem (1,0)) {v b : ℝ} (hb : v < b)
    (hs : ∀ w : Fin n → ℝ, (∀ i, 0 ≤ w i ∧ w i ≤ (q i:ℝ)) →
      p.sem (w,w)/p.sem (1,0) ≤ v) :
    ∀ᶠ r : ℕ in atTop, (p.upper q r:ℝ) < b := by
  filter_upwards [p.err_small (mul_pos (sub_pos.mpr hb) hwit),eventually_gt_atTop 0] with r he hr
  have hn : (Finset.univ : Finset (Net n r)).Nonempty :=
    ⟨fun _ => 0,Finset.mem_univ _⟩
  obtain ⟨a,_,ha⟩ := Finset.exists_mem_eq_sup' hn
    (fun a => p.eval (diagPt q a,diagPt q a))
  have hp : p.peak q r = p.eval (diagPt q a,diagPt q a) := ha
  have hh := (div_le_iff₀ hwit).mp (hs _ (diag_mem hq hr a))
  rw [upper_cast,div_lt_iff₀ hwit,hp,eval_cast]
  change p.sem (fun i => (diagPt q a i:ℝ),fun i => (diagPt q a i:ℝ)) + (p.err r:ℝ) < _
  linarith only [he,hh]

end Expr
end Tight.Search
#print axioms Tight.Search.Expr.diag_upper
#print axioms Tight.Search.Expr.upper_eventually
