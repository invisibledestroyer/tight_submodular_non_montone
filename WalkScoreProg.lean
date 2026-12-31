import WalkScoreEnds
import WalkScoreMove

/-! A deterministic oracle procedure for global endpoint comparison on a
grid. Only fractional marks among the genuine elements cause branching. -/
namespace Tight.GridRound
open Finset Sampling Compare Exec
variable {I Ω R : Type} [DecidableEq I] [Fintype Ω] [Encodable Ω]
    {Q a b k : ℕ} {S : Finset (Option I)} {z : Option I → ℕ} {i j : Option I}

def patch (A : Finset I) (Q : ℕ) (S : Finset (Option I)) (z : Option I → ℕ) (x : I) : ℚ :=
  if some x ∈ S then rate Q z x else if x ∈ A then 1 else 0

lemma patch_cast (A : Finset I) (Q : ℕ) (S : Finset (Option I)) (z : Option I → ℕ) :
    (fun x => (patch A Q S z x:ℝ)) = splice (vertex A) (realVec Q z) (marks S) := by
  funext x
  simp [patch,splice,realVec,vertex,apply_ite Rat.cast]

lemma branching_move (A : Finset I) (l : List I) (a : ℕ) (hQ : 0 < Q)
    (hz : ∀ x : I, z (some x) ≤ Q) (hi : ¬ Q ∣ z i) (hj : ¬ Q ∣ z j) :
    DetRound.branching (patch A Q S (move z i j a)) l ≤ (frac Q z S).card := by
  let F := l.toFinset.filter fun x => patch A Q S (move z i j a) x ≠ 0 ∧
    patch A Q S (move z i j a) x ≠ 1
  change F.card ≤ _
  rw [← card_image_of_injective F (Option.some_injective I)]
  apply card_le_card
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  obtain ⟨-,h0,h1⟩ := mem_filter.mp hx
  have hs : some x ∈ S := by
    by_contra hn
    by_cases he : x ∈ A
    · exact h1 (by simp [patch,hn,he])
    exact h0 (by simp [patch,hn,he])
  refine mem_filter.mpr ⟨hs,?_⟩
  by_cases hx : some x = i
  · exact hx.symm ▸ hi
  by_cases hy : some x = j
  · exact hy.symm ▸ hj
  intro hd
  rcases integral_rate (hz x) hd with he|he
  · exact h0 (by simp [patch,rate,hs,move_else hx hy,he])
  exact h1 (by simp [patch,rate,hs,move_else hx hy,he,hQ.ne'])

variable (p : Ω → ℚ) (Z : Ω → Finset I) (l : List I)

def scoreProg [Field R] (Q : ℕ) (S : Finset (Option I)) (z : Option I → ℕ) : Prog I R R :=
  Prog.sumAll fun o =>
    (DetRound.query (patch (Z o) Q S z) l (fun A => .read A .done)).bind
      fun x => .done ((p o:R) * x)

theorem score_pure [Field R] (Q : ℕ) (S : Finset (Option I)) (z : Option I → ℕ) :
    (scoreProg p Z l Q S z (R := R)).Pure :=
  Prog.Pure.sumAll fun o =>
    (DetRound.query_pure (patch (Z o) Q S z) l (R := R)
      (g := fun A => .read A .done) (fun _ _ => True.intro)).bind fun _ => True.intro

theorem score_safe (E : Env I ℝ) (w : Rate) (hl : Full l) (a : ℕ) (hQ : 0 < Q)
    (hz : ∀ x : I, z (some x) ≤ Q) (hi : ¬ Q ∣ z i) (hj : ¬ Q ∣ z j)
    (hk : (frac Q z S).card ≤ k) :
    (scoreProg p Z l Q S (move z i j a)).Safe E w
      (Fintype.card Ω * (2^k*w.value))
      (· = score (fun o => (p o:ℝ)) Z l E.value Q S (move z i j a)) := by
  apply Prog.safe_exact_sum
  intro o
  have h := DetRound.query_safe E w (patch (Z o) Q S (move z i j a)) hl.1
    (g := fun A => .read A .done) (f := E.value) (fun _ => ⟨le_rfl,rfl⟩)
  have hm := h.mono (Nat.mul_le_mul_right w.value (Nat.pow_le_pow_right (by decide : 0 < 2)
    ((branching_move _ l a hQ hz hi hj).trans hk))) (fun _ => id)
  apply hm.bind (c := 0)
  rintro _ rfl
  rw [Prog.Safe,DetRound.enumerate_eq,patch_cast]

def pickProg [Field R] (rel : R → R → Bool) (p : Ω → ℚ) (Z : Ω → Finset I)
    (l : List I) (Q : ℕ) (S : Finset (Option I)) (z : Option I → ℕ) (i j : Option I)
    (a b : ℕ) : Prog I R (Option I → ℕ) :=
  let T := insert i (insert j S)
  let x := move z i j a
  let y := move z j i b
  (scoreProg p Z l Q T x).bind fun fx =>
    (scoreProg p Z l Q T y).bind fun fy => .done (if rel fx fy then y else x)

theorem pick_pure [Field R] (rel : R → R → Bool) (p : Ω → ℚ) (Z : Ω → Finset I)
    (l : List I) (Q : ℕ) (S : Finset (Option I)) (z : Option I → ℕ) (i j : Option I)
    (a b : ℕ) : (pickProg rel p Z l Q S z i j a b).Pure :=
  (score_pure p Z l _ _ _).bind fun _ => (score_pure p Z l _ _ _).bind fun _ => True.intro

def pickCost (d k : ℕ) (w : Rate) := 2 * (d * (2^k*w.value))

variable {p Z l} {rel : ℝ → ℝ → Bool}

theorem pick_safe (E : Env I ℝ) (w : Rate) (hle : ∀ x y, rel x y = true ↔ x ≤ y)
    (hl : Full l) (hf : Submodular E.value)
    (hμ : ∀ o, 0 ≤ (p o:ℝ)) (hc : DetRound.Associated (fun o => (p o:ℝ)) Z)
    (hm : Untouched (fun o => (p o:ℝ)) Z Q S z)
    (hQ : 0 < Q) (hz : ∀ x : I, z (some x) ≤ Q) (hij : i ≠ j)
    (ha : 0 < a) (hb : 0 < b) (haj : a ≤ z j) (hbi : b ≤ z i)
    (hi : ¬ Q ∣ z i) (hj : ¬ Q ∣ z j) (hk : (frac Q z (insert i (insert j S))).card ≤ k) :
    (pickProg rel p Z l Q S z i j a b).Safe E w (pickCost (Fintype.card Ω) k w)
      (fun v => (v = move z i j a ∨ v = move z j i b) ∧
        score (fun o => (p o:ℝ)) Z l E.value Q S z ≤
          score (fun o => (p o:ℝ)) Z l E.value Q (insert i (insert j S)) v ∧
        Untouched (fun o => (p o:ℝ)) Z Q (insert i (insert j S)) v) := by
  obtain ⟨h,hx,hy⟩ := move_endpoint hl hf hμ hc hm hQ hz hij ha hb haj hbi
  rw [pickProg,pickCost,two_mul]
  apply (score_safe p Z l E w hl a hQ hz hi hj hk).bind
  rintro _ rfl
  apply (score_safe p Z l E w hl b hQ hz hj hi hk).bind (c := 0)
  rintro _ rfl
  rw [Prog.Safe]
  split
  · rename_i hh
    rw [max_eq_right ((hle _ _).mp hh)] at h
    exact ⟨Or.inr rfl,h,hy⟩
  rename_i hh
  rw [max_eq_left (le_of_not_ge (mt (hle _ _).mpr hh))] at h
  exact ⟨Or.inl rfl,h,hx⟩

end Tight.GridRound
#print axioms Tight.GridRound.pick_pure
#print axioms Tight.GridRound.pick_safe
