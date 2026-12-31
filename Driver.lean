import Algorithm

/-! Deterministic outer driver. The comparison oracle supplies one actual
set and one normalized direction at each feasible iterate. The comparator
and its optimum value enter the proof only, never the update or selection. -/
noncomputable section
namespace Tight.Driver
open Outer Algorithm

abbrev Oracle (n : ℕ) := Vec n → Finset (Fin n) × Vec n

variable {n p s : ℕ} {η α V K : ℝ} {o : Vec n}
  (P : Region n) (f : Finset (Fin n) → ℝ) (feasible : Finset (Fin n) → Prop)
  (query : Oracle n)

/-- Recurrence starting at the empty mixture. -/
def iterate (s : ℕ) : ℕ → Vec n :=
  Nat.rec (motive := fun _ => Vec n) 0 (fun _ x => project P s x (query x).2)

def candidate (s t : ℕ) : Finset (Fin n) := (query (iterate P query s t)).1

/-- Best index in the inclusive range from 0 to m. Ties retain the earlier
candidate. -/
def best (v : ℕ → ℝ) : ℕ → ℕ
  | 0 => 0
  | m + 1 =>
    let j := best v m
    if v j < v (m+1) then m+1 else j

theorem best_spec (v : ℕ → ℝ) (m : ℕ) :
    best v m ≤ m ∧ ∀ j ≤ m, v j ≤ v (best v m) := by
  induction m with
  | zero =>
    refine ⟨le_rfl, ?_⟩
    intro j hj
    rw [Nat.eq_zero_of_le_zero hj]
    exact le_rfl
  | succ m ih =>
    simp only [best]
    split
    · rename_i h
      refine ⟨le_rfl, ?_⟩
      intro j hj
      rcases Nat.eq_or_lt_of_le hj with rfl | hlt
      · exact le_rfl
      · exact (ih.2 j (Nat.le_of_lt_succ hlt)).trans h.le
    · rename_i h
      refine ⟨Nat.le_succ_of_le ih.1, ?_⟩
      intro j hj
      rcases Nat.eq_or_lt_of_le hj with rfl | hlt
      · exact le_of_not_gt h
      · exact ih.2 j (Nat.le_of_lt_succ hlt)

/-- Read out the best of exactly s² candidates when s is positive. -/
def output (s : ℕ) : Finset (Fin n) :=
  candidate P query s (best (f ∘ candidate P query s) (s^2 - 1))

/-- Local contract for the comparison oracle. Only points in P are tested. -/
structure Valid (p : ℕ) (η α V K : ℝ) (o : Vec n) : Prop where
  set_mem : ∀ x, P.mem x → feasible (query x).1
  bounded : ∀ x, P.mem x → ∀ i, |(query x).2 i| ≤ 1
  rows : ∀ x, P.mem x → DetRows p η α V (f (query x).1) K x o (query x).2

variable {P f feasible query}

theorem Valid.iterate_mem (h : Valid P f feasible query p η α V K o)
    (hs : 0 < s) (t : ℕ) : P.mem (iterate P query s t) := by
  induction t with
  | zero => exact P.start
  | succ t ih =>
    exact (project_spec P hs ih P.start (h.bounded _ ih)).1

theorem Valid.run (h : Valid P f feasible query p η α V K o)
    (hs : 0 < s) : Run P s (iterate P query s)
      (fun t => (query (iterate P query s t)).2) :=
  ⟨rfl, fun t _ => h.bounded _ (h.iterate_mem hs t), fun _ _ => rfl⟩

/-- The actual outer driver furnishes all data required by Algorithm.Det. -/
theorem profile (h : Valid P f feasible query p η α V K o)
    (hs : 0 < s) (ho : P.mem o) (hK : 0 ≤ K) (hscale : 3*K*n ≤ 2*s*η*V) :
    feasible (output P f query s) ∧
    Det p η α V (f (output P f query s)) := by
  refine ⟨h.set_mem _ (h.iterate_mem hs _), n, s, P, o, K, iterate P query s,
    (fun t => (query (iterate P query s t)).2), f ∘ candidate P query s,
    hs, ho, hK, hscale, h.run hs, ?_⟩
  intro t ht
  exact ⟨(best_spec (f ∘ candidate P query s) (s^2 - 1)).2 t (by omega),
    h.rows _ (h.iterate_mem hs t)⟩

theorem guarantee (h : Valid P f feasible query p η α V K o)
    (hs : 0 < s) (ho : P.mem o) (hK : 0 ≤ K) (hscale : 3*K*n ≤ 2*s*η*V) :
    feasible (output P f query s) ∧ (α - 7*η)*V ≤ f (output P f query s) := by
  obtain ⟨hf, hd⟩ := profile h hs ho hK hscale
  exact ⟨hf, deterministic hd⟩

theorem paper_guarantee {Λ B : ℝ}
    (h : Valid P f feasible query p η α V (Λ*n*B) o)
    (hs : 0 < s) (ho : P.mem o) (hΛ : 0 ≤ Λ) (hB : 0 ≤ B) (hBV : B ≤ V)
    (hscale : 4*Λ*n^2 ≤ s*η) :
    feasible (output P f query s) ∧ (α - 7*η)*V ≤ f (output P f query s) :=
  guarantee h hs ho (by positivity) (paper_scale hΛ hB hBV hscale)

end Tight.Driver

#print axioms Tight.Driver.profile
#print axioms Tight.Driver.guarantee
#print axioms Tight.Driver.paper_guarantee
