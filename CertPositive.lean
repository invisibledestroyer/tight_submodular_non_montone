import CertNet
import CertReindex

namespace Tight.Search.Expr
open Filter Set Certificate Hardness Repair

variable {n r : ℕ} (p : Expr (Fin n))

def err (r : ℕ) : ℚ := p.cost/r

lemma err_cast : (p.err r:ℝ) = (p.cost:ℝ) * (1/(r:ℝ)) := by
  simp [err,div_eq_mul_inv]

lemma err_small {ε : ℝ} (he : 0 < ε) : ∀ᶠ r : ℕ in atTop, (p.err r:ℝ) < ε := by
  obtain ⟨m,hm⟩ := exists_nat_gt ((p.cost:ℝ)/ε)
  filter_upwards [eventually_ge_atTop m,eventually_gt_atTop 0] with r hr hr'
  have h := hm.trans_le (show (m:ℝ) ≤ r by exact_mod_cast hr)
  rw [err,Rat.cast_div,Rat.cast_natCast,div_lt_iff₀ (by positivity : 0 < (r:ℝ)),mul_comm]
  exact (div_lt_iff₀ he).mp h

def passes (r : ℕ) : Prop :=
  ∀ a b : Net n r, p.err r < p.eval (node a b)

instance (r : ℕ) : Decidable (p.passes r) := by unfold passes; infer_instance

lemma positive (hr : 0 < r) (h : p.passes r) (x : Pair (Fin n)) (hx : x ∈ cube (Fin n)) :
    0 < p.sem x := by
  obtain ⟨a,b,hab⟩ := cube_net hr hx
  have he : (p.err r:ℝ) < p.eval (node a b) := by exact_mod_cast h a b
  rw [err_cast,eval_cast] at he
  have hl := (abs_le.mp (p.lip hx (node_mem hr a b) (by positivity) hab)).1
  linarith only [hl,he]

lemma passes_eventually (h : ∀ x ∈ cube (Fin n), 0 < p.sem x) :
    ∀ᶠ r : ℕ in atTop, p.passes r := by
  have hn : (cube (Fin n)).Nonempty := ⟨0,le_rfl,zero_le_one⟩
  obtain ⟨z,hz,hm⟩ := isCompact_Icc.exists_isMinOn hn
    (Polynomial.continuous_poly p.rational).continuousOn
  filter_upwards [p.err_small (h z hz),eventually_gt_atTop 0] with r he hr
  intro a b
  have hv := he.trans_le (hm (node_mem hr a b))
  rw [← eval_cast] at hv
  exact_mod_cast hv

def negSecond (i j : Fin n ⊕ Fin n) := minus (lit 0) (diff j (diff i p))

lemma negSecond_sem (i j : Fin n ⊕ Fin n) (x : Pair (Fin n)) :
    (p.negSecond i j).sem x = -partialAt (partialAt p.sem i) j x := by
  simp [negSecond,sem,diff_spec]

def checks (r : ℕ) : Prop :=
  0 < r ∧ p.passes r ∧ ∀ i j, (p.negSecond i j).passes r

instance (r : ℕ) : Decidable (p.checks r) := by unfold checks; infer_instance

lemma checks_sound (h : p.checks r) :
    (∀ x ∈ cube (Fin n), 0 < p.sem x) ∧
    ∀ i j x, x ∈ cube (Fin n) → partialAt (partialAt p.sem i) j x < 0 := by
  refine ⟨p.positive h.1 h.2.1,?_⟩
  intro i j x hx
  have hh := (p.negSecond i j).positive h.1 (h.2.2 i j) x hx
  rwa [negSecond_sem,neg_pos] at hh

lemma checks_eventually (hp : ∀ x ∈ cube (Fin n), 0 < p.sem x)
    (hh : ∀ i j x, x ∈ cube (Fin n) → partialAt (partialAt p.sem i) j x < 0) :
    ∀ᶠ r : ℕ in atTop, p.checks r := by
  have he : ∀ᶠ r : ℕ in atTop, ∀ i j, (p.negSecond i j).passes r := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    exact (p.negSecond i j).passes_eventually fun x hx => by
      rw [negSecond_sem,neg_pos]
      exact hh i j x hx
  filter_upwards [eventually_gt_atTop 0,p.passes_eventually hp,he] with r h₁ h₂ h₃
  exact ⟨h₁,h₂,h₃⟩

end Tight.Search.Expr
#print axioms Tight.Search.Expr.checks_sound
#print axioms Tight.Search.Expr.checks_eventually
