import WalkBase

/-! A bounded descending scan finds a farthest feasible integral transfer.
If neither endpoint becomes integral, the next unit step is blocked. -/
namespace Tight.GridRound
open Finset

def scanMax : ℕ → (ℕ → Bool) → ℕ
  | 0, _ => 0
  | m+1, answer => if answer (m+1) then m+1 else scanMax m answer

variable {m q t : ℕ} {answer answer' : ℕ → Bool}

lemma scanMax_congr (h : ∀ t ≤ m, answer t = answer' t) :
    scanMax m answer = scanMax m answer' := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [scanMax,scanMax,h _ le_rfl,ih (fun t ht => h t (Nat.le_succ_of_le ht))]

lemma scanMax_le (m : ℕ) (answer : ℕ → Bool) : scanMax m answer ≤ m := by
  induction m with
  | zero => exact le_rfl
  | succ m ih =>
    rw [scanMax]
    split
    · exact le_rfl
    exact Nat.le_succ_of_le ih

lemma scanMax_ok (h : answer 0 = true) (m : ℕ) : answer (scanMax m answer) = true := by
  induction m with
  | zero => exact h
  | succ m ih =>
    rw [scanMax]
    split
    · assumption
    exact ih

lemma le_scanMax (ht : t ≤ m) (h : answer t = true) : t ≤ scanMax m answer := by
  induction m with
  | zero => exact ht
  | succ m ih =>
    rw [scanMax]
    split
    · exact ht
    rename_i hn
    exact ih (Nat.le_of_lt_succ (lt_of_le_of_ne ht (by rintro rfl; contradiction)))

variable {V : Type} [DecidableEq V] {z : V → ℕ} {r : Finset V → ℕ} {i j : V}
    {test : (V → ℕ) → Bool}

def largest (q : ℕ) (test : (V → ℕ) → Bool) (z : V → ℕ) (i j : V) : ℕ :=
  scanMax (min q (z j)) (fun t => test (move z i j t))

lemma move_zero (z : V → ℕ) (i j : V) : move z i j 0 = z := by
  ext x
  simp [move]

lemma move_add (hij : i ≠ j) (a b : ℕ) :
    move (move z i j a) i j b = move z i j (a+b) := by
  funext x
  by_cases hi : x = i
  · subst x
    simp only [move_self hij,add_assoc]
  by_cases hj : x = j
  · subst x
    simp only [move_donor hij,Nat.sub_sub]
  simp only [move_else hi hj]

lemma largest_le (q : ℕ) (test : (V → ℕ) → Bool) (z : V → ℕ) (i j : V) :
    largest q test z i j ≤ min q (z j) := scanMax_le _ _

lemma largest_pos (hq : 0 < q) (hj : 0 < z j) (h : test (move z i j 1) = true) :
    0 < largest q test z i j :=
  le_scanMax (answer := fun t => test (move z i j t)) (t := 1) (le_min hq hj) h

theorem scanMax_spec (hz : Feasible r z) (hij : i ≠ j)
    (hcap : (∀ y, Feasible r y → y i ≤ q) ∨ (∀ y, Feasible r y → y j ≤ q))
    (ht : ∀ t ≤ min q (z j), answer t = true ↔ Feasible r (move z i j t)) :
    let a := scanMax (min q (z j)) answer
    a ≤ z j ∧ Feasible r (move z i j a) ∧
      (¬q ∣ move z i j a i → ¬q ∣ move z i j a j →
        ¬ Feasible r (move (move z i j a) i j 1)) := by
  let a := scanMax (min q (z j)) answer
  have ha : a ≤ min q (z j) := scanMax_le _ _
  have hj := ha.trans (min_le_right _ _)
  have h₀ : answer 0 = true := (ht 0 (Nat.zero_le _)).mpr (by rwa [move_zero])
  have hfe := (ht a ha).mp (scanMax_ok h₀ _)
  refine ⟨hj,hfe,?_⟩
  change (¬q ∣ move z i j a i) → (¬q ∣ move z i j a j) →
    ¬ Feasible r (move (move z i j a) i j 1)
  intro hi' hj' h
  rw [move_self hij] at hi'
  rw [move_donor hij] at hj'
  have hlt : a < z j := lt_of_le_of_ne hj fun e => hj' (by rw [e,Nat.sub_self]; exact dvd_zero _)
  have hq : a < q := by
    rcases hcap with hc|hc
    · have hb := hc _ hfe
      rw [move_self hij] at hb
      have he : z i + a ≠ q := fun e => hi' (by rw [e])
      omega
    exact hlt.trans_le (hc _ hz)
  rw [move_add hij] at h
  have hs : a+1 ≤ min q (z j) := le_min hq hlt
  exact (Nat.not_succ_le_self a) (le_scanMax hs ((ht _ hs).mpr h))

variable {I : Type} [DecidableEq I] {v : Option I → ℕ} {R : Finset (Option I) → ℕ}
  {x y : Option I} {oracle : (Option I → ℕ) → Bool}

theorem largest_spec (hz : Feasible R v) (hij : x ≠ y)
    (hcap : ∀ w, Feasible R w → ∀ k : I, w (some k) ≤ q)
    (ht : ∀ t ≤ min q (v y), oracle (move v x y t) = true ↔ Feasible R (move v x y t)) :
    let a := largest q oracle v x y
    a ≤ v y ∧ Feasible R (move v x y a) ∧
      (¬q ∣ move v x y a x → ¬q ∣ move v x y a y →
        ¬ Feasible R (move (move v x y a) x y 1)) := by
  refine scanMax_spec (answer := fun t => oracle (move v x y t)) hz hij ?_ ht
  cases x with
  | some k => exact .inl (fun w hw => hcap w hw k)
  | none =>
    cases y with
    | some k => exact .inr (fun w hw => hcap w hw k)
    | none => contradiction

end Tight.GridRound
#print axioms Tight.GridRound.scanMax_congr
#print axioms Tight.GridRound.largest_pos
#print axioms Tight.GridRound.scanMax_spec
#print axioms Tight.GridRound.largest_spec
