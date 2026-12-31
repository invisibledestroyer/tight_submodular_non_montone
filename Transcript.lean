import Std

/-!
# Lemma 3, Step 2. Conditioning on the algorithm's coins

Queries and outputs both range over all subsets, represented by an arbitrary
type Q. Answers can have any type. Public information, independence tests and
local computation are folded into the selection of the next query.

The tree version covers terminating decision trees. The state-machine version
requires only one finite reference transcript, without a uniform depth or
termination on unrelated paths.
Count bounds use finite lists of secrets, allowing repetitions.
-/

namespace MatroidReview.Transcript

inductive Tree (Q A : Type) where
  | done (out : Q)
  | ask (q : Q) (next : A → Tree Q A)

variable {Q A S : Type}

/-- The state machine either returns an output or issues a query followed
    by a state transition depending on the answer. A missing step models
    local divergence. The list records the output as its final test. -/
inductive Path {M : Type} (step : M → Option (Sum Q (Q × (A → M)))) (f : Q → A) :
    M → List Q → Q × A → Prop where
  | done {m q} (h : step m = some (.inl q)) : Path step f m [q] (q, f q)
  | ask {m q k qs result} (h : step m = some (.inr (q, k)))
      (rest : Path step f (k (f q)) qs result) : Path step f m (q :: qs) result

/-- Only termination on the reference path is needed for this transfer. -/
theorem replay_path {M : Type} {step : M → Option (Sum Q (Q × (A → M)))}
    {f g : Q → A} {m : M} {qs : List Q} {r : Q × A} (p : Path step f m qs r)
    (agree : ∀ q ∈ qs, g q = f q) : Path step g m qs r := by
  induction p with
  | @done m q h =>
    rw [← agree q (by simp)]
    exact .done h
  | @ask m q k qs result h _ ih =>
    apply Path.ask h
    rw [agree q (by simp)]
    exact ih (fun x hx => agree x (by simp [hx]))

def run (f : Q → A) : Tree Q A → Q × A
  | .done out => (out, f out)
  | .ask q next => run f (next (f q))

def cost (f : Q → A) : Tree Q A → Nat
  | .done _ => 0
  | .ask q next => cost f (next (f q)) + 1

/-- Include the output even when the algorithm did not query its value. -/
def tests (f : Q → A) : Tree Q A → List Q
  | .done out => [out]
  | .ask q next => q :: tests f (next (f q))

theorem tests_length (f : Q → A) (t : Tree Q A) :
    (tests f t).length = cost f t + 1 := by
  induction t with
  | done out => rfl
  | ask q next ih => simp [tests, cost, ih]

/-- Agreement is required only at queries from the reference path. -/
theorem replay (f g : Q → A) (t : Tree Q A)
    (h : ∀ q ∈ tests f t, g q = f q) : run g t = run f t := by
  induction t with
  | done out => simp [run, h out (by simp [tests])]
  | ask q next ih =>
    rw [run, run, h q (by simp [tests])]
    exact ih _ (fun x hx => h x (by simp [tests, hx]))

private theorem count_union (secrets : List S) (bad left right : S → Bool)
    (h : ∀ s, bad s = true → left s = true ∨ right s = true) :
    secrets.countP bad ≤ secrets.countP left + secrets.countP right := by
  induction secrets with
  | nil => simp
  | cons s ss ih =>
    rw [List.countP_cons, List.countP_cons, List.countP_cons]
    have := h s
    split <;> split <;> split <;> grind

/-- A union bound for an arbitrary bad event covered by finitely many tests.
    The tests may repeat, and no independence between them is assumed. -/
theorem count_by_tests (secrets : List S) (qs : List Q)
    (fail : Q → S → Bool) (B : Nat) (hB : ∀ q, secrets.countP (fail q) ≤ B)
    (bad : S → Bool)
    (cover : ∀ s, bad s = true → ∃ q ∈ qs, fail q s = true) :
    secrets.countP bad ≤ qs.length * B := by
  induction qs generalizing bad with
  | nil =>
    have hf : ∀ s, bad s = false := by
      intro s
      have := cover s
      simp at this
      exact this
    simp [show bad = (fun _ => false) from funext hf]
  | cons q qs ih =>
    let tail := fun s => qs.any (fun x => fail x s)
    have hc : ∀ s, bad s = true → fail q s = true ∨ tail s = true := by
      intro s hs
      obtain ⟨x, hx, hf⟩ := cover s hs
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Or.inl hf
      · exact Or.inr (List.any_eq_true.mpr ⟨x, hx, hf⟩)
    have ht := ih tail (fun _ h => List.any_eq_true.mp h)
    have hu := count_union secrets bad (fail q) tail hc
    have hq := hB q
    rw [List.length_cons, Nat.succ_mul]
    omega

variable [DecidableEq Q] [DecidableEq A]

def mismatch (f : Q → A) (g : S → Q → A) (t : Tree Q A) (s : S) : Bool :=
  decide (run (g s) t ≠ run f t)

/-- If each fixed query distinguishes at most B secrets then the adaptive
    algorithm's output or output value differs on at most (Q_ref + 1) B. -/
theorem adaptive_bound (secrets : List S) (f : Q → A) (g : S → Q → A)
    (B : Nat) (hB : ∀ q, secrets.countP (fun s => decide (g s q ≠ f q)) ≤ B)
    (t : Tree Q A) :
    secrets.countP (mismatch f g t) ≤ (cost f t + 1) * B := by
  rw [← tests_length]
  apply count_by_tests secrets (tests f t) (fun q s => decide (g s q ≠ f q)) B hB
  intro s hs
  have hne : run (g s) t ≠ run f t := of_decide_eq_true hs
  apply Classical.byContradiction
  intro h
  apply hne
  apply replay
  intro q hq
  apply Classical.byContradiction
  intro hq'
  exact h ⟨q, hq, decide_eq_true hq'⟩

/-- Sum over coin outcomes before normalizing. The cost on the right is the
    sum of reference query counts, not the maximum over the coin outcomes. -/
theorem average_bound (secrets : List S) (f : Q → A) (g : S → Q → A)
    (B : Nat) (hB : ∀ q, secrets.countP (fun s => decide (g s q ≠ f q)) ≤ B)
    (coins : List (Tree Q A)) :
    (coins.map (fun t => secrets.countP (mismatch f g t))).sum ≤
      ((coins.map (cost f)).sum + coins.length) * B := by
  induction coins with
  | nil => simp
  | cons t ts ih =>
    have ht := adaptive_bound secrets f g B hB t
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, List.length_cons]
    rw [show cost f t + (ts.map (cost f)).sum + (ts.length + 1) =
      (cost f t + 1) + ((ts.map (cost f)).sum + ts.length) by omega, Nat.add_mul]
    exact Nat.add_le_add ht ih

end MatroidReview.Transcript

