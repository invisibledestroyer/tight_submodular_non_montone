import Prefix
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp

/-! Product sampling and the exchange step of §7. Expectations are finite,
conditional on the history before the current drawing stage. A list gives
the order of independent yes/no trials. -/

noncomputable section
namespace Tight.Sampling
open Finset Tight.Compare

variable {I Ω : Type*} [DecidableEq I] {l : List I} {f : Finset I → ℝ}
  {z : I → ℝ} {i j : I}

/-- Average over a fresh Bernoulli bit, given the remaining set. -/
def trial (p : ℝ) (i : I) (f : Finset I → ℝ) (U : Finset I) : ℝ :=
  (1 - p) * f U + p * f (insert i U)

/-- Recursion for independent draws. -/
def draw : List I → (I → ℝ) → (Finset I → ℝ) → ℝ
  | [], _, f => f ∅
  | i :: l, z, f => draw l z (trial (z i) i f)

theorem draw_order {k : List I} (hp : l.Perm k) :
    draw l z f = draw k z f := by
  induction hp generalizing f with
  | nil => rfl
  | cons i h ih => exact ih
  | swap i j l =>
    simp only [draw]
    apply congrArg (draw l z)
    funext U
    unfold trial
    rw [insert_comm i j]
    ring
  | trans _ _ h k => exact h.trans k

theorem draw_congr {y : I → ℝ} (he : ∀ k ∈ l, z k = y k) :
    draw l z f = draw l y f := by
  induction l generalizing f with
  | nil => rfl
  | cons i l ih =>
    rw [draw, draw, he i List.mem_cons_self]
    apply ih
    exact fun j hj => he j (List.mem_cons_of_mem _ hj)

theorem draw_mono {g : Finset I → ℝ} (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ U, f U ≤ g U) : draw l z f ≤ draw l z g := by
  induction l generalizing f g with
  | nil => exact h ∅
  | cons i l ih =>
    rw [draw, draw]
    apply ih
    intro U
    exact add_le_add (mul_le_mul_of_nonneg_left (h U) (sub_nonneg.mpr (hz i).2))
      (mul_le_mul_of_nonneg_left (h _) (hz i).1)

theorem draw_linear {g : Finset I → ℝ} (a b : ℝ) :
    draw l z (fun U => a * f U + b * g U) = a * draw l z f + b * draw l z g := by
  induction l generalizing f g with
  | nil => rfl
  | cons i l ih =>
    simp only [draw]
    rw [← ih]
    apply congrArg (draw l z)
    funext U
    unfold trial
    ring

/-- The sampled marginal uses the same remaining set for both oracle calls. -/
def gain (f : Finset I → ℝ) (i : I) (U : Finset I) : ℝ :=
  f (insert i (U.erase i)) - f (U.erase i)

/-- Finite difference definition of the gradient component. -/
def partialValue (l : List I) (f : Finset I → ℝ) (z : I → ℝ) (i : I) : ℝ :=
  draw l (Function.update z i 1) f - draw l (Function.update z i 0) f

theorem draw_excludes {g : Finset I → ℝ} (hi : i ∉ l)
    (he : ∀ U, i ∉ U → f U = g U) : draw l z f = draw l z g := by
  induction l generalizing f g with
  | nil => exact he ∅ (notMem_empty _)
  | cons j l ih =>
    obtain ⟨hne, htl⟩ := not_or.mp (by simpa only [List.mem_cons] using hi)
    rw [draw, draw]
    apply ih htl
    intro U hu
    unfold trial
    rw [he U hu, he _ (by simp [hne, hu])]

theorem draw_update (hl : l.Nodup) (hi : i ∈ l) (t : ℝ) :
    draw l (Function.update z i t) f = draw (l.erase i) z (trial t i f) := by
  rw [draw_order (List.perm_cons_erase hi), draw, Function.update_self]
  apply draw_congr
  intro k hk
  have hn : k ≠ i := by
    rintro rfl
    exact hl.not_mem_erase hk
  exact Function.update_of_ne hn _ _

theorem partial_erased (hl : l.Nodup) (hi : i ∈ l) :
    partialValue l f z i = draw (l.erase i) z (fun U => f (insert i U) - f U) := by
  have he := draw_linear (l := l.erase i) (z := z)
    (f := fun U => f (insert i U)) (g := f) 1 (-1)
  simp only [one_mul, neg_one_mul, ← sub_eq_add_neg] at he
  unfold partialValue
  rw [draw_update hl hi, draw_update hl hi, he]
  simp [show trial 1 i f = fun U => f (insert i U) by ext; simp [trial],
    show trial 0 i f = f by ext; simp [trial]]

/-- Separate affinity shows that the finite difference is the derivative. -/
theorem partial_derivative (hl : l.Nodup) (hi : i ∈ l) (t : ℝ) :
    HasDerivAt (fun r => draw l (Function.update z i r) f)
      (partialValue l f z i) t := by
  let A := draw (l.erase i) z f
  let B := draw (l.erase i) z (fun U => f (insert i U))
  have he : (fun r => draw l (Function.update z i r) f) =
      fun r => (1 - r) * A + r * B := by
    funext r
    rw [draw_update hl hi]
    exact draw_linear (f := f) (g := fun U => f (insert i U)) (1 - r) r
  have hp : partialValue l f z i = B - A := by
    unfold partialValue
    have h1 := congrFun he 1
    have h0 := congrFun he 0
    linarith only [h1, h0]
  rw [he, hp]
  have h := (((hasDerivAt_id' t).const_sub (1 : ℝ)).mul_const A).add
    ((hasDerivAt_id' t).mul_const B)
  convert h using 1
  ring

theorem draw_gain (hl : l.Nodup) (hi : i ∈ l) :
    draw l z (gain f i) = partialValue l f z i := by
  rw [partial_erased hl hi, draw_order (List.perm_cons_erase hi), draw]
  apply draw_excludes hl.not_mem_erase
  intro U hu
  simp only [trial, gain, erase_insert hu, erase_eq_of_notMem hu]
  ring

section Laws
variable [Fintype Ω] {p : Ω → ℝ} {U : Ω → Finset I}

/-- A finite sampler has the independent bit law on all payoff tests.
The law is required for each probe separately. -/
def ProductLaw (p : Ω → ℝ) (U : Ω → Finset I) (l : List I) (z : I → ℝ) : Prop :=
  ∀ f, ∑ ω, p ω * f (U ω) = draw l z f

theorem sample_marginal (h : ProductLaw p U l z) (hl : l.Nodup) (hi : i ∈ l) :
    ∑ ω, p ω * gain f i (U ω) = partialValue l f z i := by
  rw [h (gain f i), draw_gain hl hi]

theorem sample_increment {V : Ω → Finset I} {y : I → ℝ}
    (h : ProductLaw p U l z) (k : ProductLaw p V l y) :
    ∑ ω, p ω * (f (U ω) - f (V ω)) = draw l z f - draw l y f := by
  simp only [mul_sub, sum_sub_distrib, h f, k f]

end Laws

section Masses

theorem draw_const (r : ℝ) : draw l z (fun _ => r) = r := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    have he : trial (z i) i (fun _ => r) = fun _ => r := by
      ext
      unfold trial
      ring
    rw [draw, he, ih]

theorem draw_scalar (r : ℝ) :
    draw l z (fun U => r * f U) = r * draw l z f := by
  simpa only [zero_mul, add_zero] using
    (draw_linear (l := l) (z := z) (f := f) (g := f) r 0)

theorem draw_sum {J : Type*} [Fintype J] (g : J → Finset I → ℝ) :
    draw l z (fun U => ∑ j, g j U) = ∑ j, draw l z (g j) := by
  induction l generalizing g with
  | nil => simp [draw]
  | cons i l ih =>
    simp only [draw]
    rw [← ih (fun j => trial (z i) i (g j))]
    apply congrArg (draw l z)
    ext
    simp only [trial, mul_sum, sum_add_distrib]

/-- Probability mass of U under independent bits. The list need not
contain all elements, so outcomes outside its support have mass zero. -/
def mass (l : List I) (z : I → ℝ) (U : Finset I) : ℝ :=
  if U ⊆ l.toFinset then ∏ i ∈ l.toFinset, (if i ∈ U then z i else 1 - z i) else 0

theorem draw_mass (hl : l.Nodup) (U : Finset I) :
    draw l z (fun V => if U = V then 1 else 0) = mass l z U := by
  induction l generalizing U with
  | nil => simp [draw, mass]
  | cons i l ih =>
    obtain ⟨hi, ht⟩ := List.nodup_cons.mp hl
    have hni : i ∉ l.toFinset := by simpa using hi
    rw [draw]
    by_cases hu : i ∈ U
    · have he : draw l z (trial (z i) i (fun V => if U = V then 1 else 0)) =
          draw l z (fun V => z i * (if U.erase i = V then 1 else 0)) := by
        apply draw_excludes hi
        intro V hv
        have hne : U ≠ V := by rintro rfl; contradiction
        have hs : U = insert i V ↔ U.erase i = V :=
          ⟨fun h => by rw [h, erase_insert hv], fun h => by rw [← h, insert_erase hu]⟩
        simp [trial, hne, hs]
      rw [he, draw_scalar, ih ht]
      have hsub : U ⊆ insert i l.toFinset ↔ U.erase i ⊆ l.toFinset := by
        simp only [Finset.subset_iff, mem_insert, mem_erase]
        grind
      have hp : (∏ k ∈ l.toFinset, (if k ∈ U.erase i then z k else 1 - z k)) =
          ∏ k ∈ l.toFinset, (if k ∈ U then z k else 1 - z k) := by
        apply prod_congr rfl
        intro k hk
        have hk' : k ≠ i := by rintro rfl; contradiction
        have hm : k ∈ U.erase i ↔ k ∈ U := by rw [mem_erase]; exact and_iff_right hk'
        simp only [hm]
      simp only [mass, List.toFinset_cons, hsub, hp, prod_insert hni, if_pos hu]
      split <;> simp
    · have he : trial (z i) i (fun V => if U = V then (1 : ℝ) else 0) =
          fun V => (1 - z i) * (if U = V then 1 else 0) := by
        ext V
        have hne : U ≠ insert i V := by
          intro h
          exact hu (h.symm ▸ mem_insert_self _ _)
        simp [trial, hne]
      rw [he, draw_scalar, ih ht]
      have hsub : U ⊆ insert i l.toFinset ↔ U ⊆ l.toFinset := by
        simp only [Finset.subset_iff, mem_insert]
        grind
      simp only [mass, List.toFinset_cons, hsub, prod_insert hni, if_neg hu]
      split <;> simp

/-- Concrete sampler for one independent subset. -/
theorem product_law [Fintype I] (hl : l.Nodup) :
    ProductLaw (mass l z) id l z := by
  intro f
  let g := fun U V : Finset I => f U * (if U = V then 1 else 0)
  have he : (fun V => ∑ U, g U V) = f := by
    ext V
    simp [g]
  have h := draw_sum (l := l) (z := z) g
  rw [he] at h
  rw [h]
  apply sum_congr rfl
  intro U _
  unfold g
  rw [draw_scalar, draw_mass hl, mul_comm]
  rfl

theorem product_probabilities [Fintype I] (hl : l.Nodup)
    (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1) :
    (∀ U, 0 ≤ mass l z U) ∧ ∑ U, mass l z U = 1 := by
  constructor
  · intro U
    rw [← draw_mass hl]
    have h := draw_mono (l := l) (z := z) (f := fun _ => 0)
      (g := fun V => if U = V then 1 else 0) hz
      (fun V => by by_cases h : U = V <;> simp [h])
    rwa [draw_const] at h
  · simpa [draw_const] using product_law (z := z) hl (fun _ => 1)

/-- Each probe may live on the full space of all algorithm draws.
Only the distribution of this particular probe needs to be checked. -/
theorem ProductLaw.of_masses [Fintype I] [Fintype Ω] {p : Ω → ℝ}
    (U : Ω → Finset I) (hl : l.Nodup)
    (hm : ∀ V, (∑ ω, if U ω = V then p ω else 0) = mass l z V) :
    ProductLaw p U l z := by
  intro f
  rw [← product_law (z := z) hl f]
  simp only [← hm, sum_mul]
  rw [sum_comm (s := (univ : Finset (Finset I)))]
  apply sum_congr rfl
  intro ω _
  simp [ite_mul]

end Masses

section Exchange

/-- The exchange line changes i by -t and j by +t. -/
def shift (z : I → ℝ) (i j : I) (t : ℝ) : I → ℝ :=
  Function.update (Function.update z i (z i - t)) j (z j + t)

theorem draw_shift (hl : l.Nodup) (hi : i ∈ l) (hj : j ∈ l) (hne : i ≠ j) (t : ℝ) :
    draw l (shift z i j t) f =
      draw ((l.erase j).erase i) z (trial (z i - t) i (trial (z j + t) j f)) := by
  unfold shift
  rw [draw_update hl hj, draw_update (hl.erase j) ((List.mem_erase_of_ne hne).mpr hi)]

theorem shift_zero (z : I → ℝ) (i j : I) : shift z i j 0 = z := by
  simp [shift]

/-- Conditional on all other bits, the gain in expected value is ab
times the nonnegative discrete submodularity slack. -/
theorem two_bit_identity (U : Finset I) (x y a b : ℝ) (hab : a + b ≠ 0) :
    b / (a + b) * trial (x - a) i (trial (y + a) j f) U +
      a / (a + b) * trial (x + b) i (trial (y - b) j f) U -
      trial x i (trial y j f) U =
      a * b * (f (insert i U) + f (insert j U) - f (insert j (insert i U)) - f U) := by
  unfold trial
  field_simp
  ring

theorem two_bit_exchange (hf : Submodular f) (hne : i ≠ j)
    (U : Finset I) (x y : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    trial x i (trial y j f) U ≤
    b / (a + b) * trial (x - a) i (trial (y + a) j f) U +
    a / (a + b) * trial (x + b) i (trial (y - b) j f) U := by
  have hu : insert i U ∪ insert j U = insert j (insert i U) := by
    ext k
    simp only [mem_union, mem_insert]
    tauto
  have ht : insert i U ∩ insert j U = U := by
    ext k
    simp only [mem_inter, mem_insert]
    by_cases h : k = i
    · simp [h, hne]
    · simp [h]
      exact fun hk => Or.inr hk
  have h := hf (insert i U) (insert j U)
  rw [hu, ht] at h
  apply sub_nonneg.mp
  rw [two_bit_identity U x y a b (add_pos ha hb).ne']
  exact mul_nonneg (mul_pos ha hb).le (by linarith only [h])

/-- One actual b/(a+b) versus a/(a+b) exchange raises the expected
multilinear value. The caller ensures the two endpoint vectors are feasible. -/
theorem exchange (hf : Submodular f) (hl : l.Nodup)
    (hi : i ∈ l) (hj : j ∈ l) (hne : i ≠ j)
    (hz : ∀ k, 0 ≤ z k ∧ z k ≤ 1) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    draw l z f ≤ b / (a + b) * draw l (shift z i j a) f +
      a / (a + b) * draw l (shift z i j (-b)) f := by
  have h0 := draw_shift (z := z) (f := f) hl hi hj hne 0
  rw [shift_zero, sub_zero, add_zero] at h0
  rw [h0, draw_shift hl hi hj hne, draw_shift hl hi hj hne, sub_neg_eq_add,
    ← sub_eq_add_neg, ← draw_linear]
  exact draw_mono hz (fun U => two_bit_exchange hf hne U (z i) (z j) ha hb)

def vertex (U : Finset I) (i : I) : ℝ := if i ∈ U then 1 else 0

theorem at_vertex (l : List I) (U : Finset I) :
    draw l (vertex U) f = f (l.toFinset ∩ U) := by
  induction l generalizing f with
  | nil => simp [draw]
  | cons i l ih =>
    rw [draw, ih, List.toFinset_cons]
    by_cases h : i ∈ U
    · have he : insert i l.toFinset ∩ U = insert i (l.toFinset ∩ U) := by
        ext j
        by_cases hj : j = i <;> simp [hj, h]
      simp [trial, vertex, h, he]
    · have he : insert i l.toFinset ∩ U = l.toFinset ∩ U := by
        ext j
        by_cases hj : j = i <;> simp [hj, h]
      simp [trial, vertex, h, he]

/-- A finite exchange tree with its mean terminal payoff. Existence of
feasible exchanges in the matroid and construction of the starting mixture
are separate from this expectation statement. -/
inductive Rounded (l : List I) (f : Finset I → ℝ) : (I → ℝ) → ℝ → Prop
  | leaf (U : Finset I) (hU : U ⊆ l.toFinset) : Rounded l f (vertex U) (f U)
  | node {z : I → ℝ} {i j : I} {a b A B : ℝ}
      (hi : i ∈ l) (hj : j ∈ l) (hne : i ≠ j)
      (hz : ∀ k, 0 ≤ z k ∧ z k ≤ 1) (ha : 0 < a) (hb : 0 < b)
      (left : Rounded l f (shift z i j a) A) (right : Rounded l f (shift z i j (-b)) B) :
      Rounded l f z (b / (a + b) * A + a / (a + b) * B)

theorem Rounded.bound {r : ℝ} (hf : Submodular f) (hl : l.Nodup)
    (h : Rounded l f z r) : draw l z f ≤ r := by
  induction h with
  | leaf U hu => rw [at_vertex, inter_eq_right.mpr hu]
  | node hi hj hne hz ha hb _ _ hleft hright =>
    exact (exchange hf hl hi hj hne hz ha hb).trans
      (add_le_add (mul_le_mul_of_nonneg_left hleft (div_nonneg hb.le (add_pos ha hb).le))
        (mul_le_mul_of_nonneg_left hright (div_nonneg ha.le (add_pos ha hb).le)))

end Exchange

section Probes
variable [Fintype Ω] {p : Ω → ℝ} {r : ℝ} {v : Ω → ℝ}

/-- A marginal probe, with an explicit zero case for inactive elements. -/
inductive MarginalProbe (p : Ω → ℝ) (l : List I) (f : Finset I → ℝ) (i : I) :
    (Ω → ℝ) → ℝ → Prop
  | inactive : MarginalProbe p l f i (fun _ => 0) 0
  | active (z : I → ℝ) (U : Ω → Finset I) (h : ProductLaw p U l z) (hi : i ∈ l) :
      MarginalProbe p l f i (fun ω => gain f i (U ω)) (partialValue l f z i)

/-- The two independent-law samples for a prefix increment. -/
inductive IncrementProbe (p : Ω → ℝ) (l : List I) (f : Finset I → ℝ) :
    (Ω → ℝ) → ℝ → Prop
  | inactive : IncrementProbe p l f (fun _ => 0) 0
  | active (z y : I → ℝ) (U V : Ω → Finset I)
      (h : ProductLaw p U l z) (k : ProductLaw p V l y) :
      IncrementProbe p l f (fun ω => f (U ω) - f (V ω)) (draw l z f - draw l y f)

theorem MarginalProbe.mean (hl : l.Nodup) (h : MarginalProbe p l f i v r) :
    (∑ ω, p ω * v ω) = r := by
  cases h with
  | inactive => simp
  | active _ _ h hi => exact sample_marginal h hl hi

theorem IncrementProbe.mean (h : IncrementProbe p l f v r) :
    (∑ ω, p ω * v ω) = r := by
  cases h with
  | inactive => simp
  | active _ _ _ _ h k => exact sample_increment h k

variable {X D N : Type*} [Fintype X] [Fintype D]
  {a : Grid I X D N} (μ : Dual X D N) (ξ : ℝ)

/-- The probes of Algorithm 4 indexed by dense rows, sparse rows and elements. -/
structure Samples (p : Ω → ℝ) (l : List I) (f : Finset I → ℝ) (a : Grid I X D N) where
  dense : D → I → Ω → ℝ
  sparse : X → I → Ω → ℝ
  top : I → Ω → ℝ
  h_dense : ∀ j i, MarginalProbe p l f i (dense j i) (a.g j i)
  h_sparse : ∀ X i, MarginalProbe p l f i (sparse X i) (a.m X i)
  h_top : ∀ i, IncrementProbe p l f (top i) (a.π i)

variable (s : Samples p l f a)

def sampled (ω : Ω) (i : I) : ℝ :=
  (∑ j, (a.p j / a.x i) * (μ.neg j - μ.pos j) * s.dense j i ω) +
  ξ * (∑ X, μ.sparse X * s.sparse X i ω) - μ.last * s.top i ω

omit [DecidableEq I] in
theorem weighted_mean {J : Type*} [Fintype J] (c : J → ℝ) (v : J → Ω → ℝ)
    (r : J → ℝ) (hm : ∀ j, (∑ ω, p ω * v j ω) = r j) :
    (∑ ω, p ω * ∑ j, c j * v j ω) = ∑ j, c j * r j := by
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [← hm j, mul_sum]
  apply sum_congr rfl
  intro ω _
  ring

theorem sampled_mean (hl : l.Nodup) (i : I) :
    (∑ ω, p ω * sampled μ ξ s ω i) = direction a μ ξ i := by
  unfold sampled direction densePrice sparsePrice
  simp only [mul_sub, mul_add, sum_sub_distrib, sum_add_distrib]
  conv_lhs =>
    arg 1
    arg 2
    arg 2
    ext ω
    rw [mul_left_comm (p ω) ξ]
  conv_lhs =>
    arg 2
    arg 2
    ext ω
    rw [mul_left_comm (p ω) μ.last]
  rw [← mul_sum, ← mul_sum, (s.h_top i).mean]
  rw [weighted_mean _ (fun j => s.dense j i) (fun j => a.g j i)
      (fun j => (s.h_dense j i).mean hl),
      weighted_mean _ (fun j => s.sparse j i) (fun j => a.m j i)
      (fun j => (s.h_sparse j i).mean hl)]

theorem sampled_pairing [Fintype I] (hl : l.Nodup) :
    (∑ ω, p ω * ∑ i, sampled μ ξ s ω i * (a.o i - a.x i)) = pairing a μ ξ := by
  unfold pairing
  simp only [mul_sum, ← mul_assoc]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← sum_mul, sampled_mean μ ξ s hl]

omit [DecidableEq I] in
theorem payoff_difference {B : ℝ} (hb : ∀ U, 0 ≤ f U ∧ f U ≤ B)
    (U V : Finset I) : |f U - f V| ≤ B := by
  rw [abs_le]
  constructor <;> linarith only [(hb U).1, (hb U).2, (hb V).1, (hb V).2]

theorem MarginalProbe.bound {B : ℝ} (hb : ∀ U, 0 ≤ f U ∧ f U ≤ B)
    (h : MarginalProbe p l f i v r) (ω : Ω) : |v ω| ≤ B := by
  cases h with
  | inactive => simpa using (hb ∅).1.trans (hb ∅).2
  | active => exact payoff_difference hb _ _

theorem IncrementProbe.bound {B : ℝ} (hb : ∀ U, 0 ≤ f U ∧ f U ≤ B)
    (h : IncrementProbe p l f v r) (ω : Ω) : |v ω| ≤ B := by
  cases h with
  | inactive => simpa using (hb ∅).1.trans (hb ∅).2
  | active => exact payoff_difference hb _ _

/-- The pathwise coordinate bound in §7.4, with B = n B₀.
Only active dense probes need the ratio bound. -/
theorem sampled_bound [Fintype N] {B : ℝ} (hb : ∀ U, 0 ≤ f U ∧ f U ≤ B)
    (hξ : |ξ| ≤ 1) (ω : Ω) (i : I)
    (hactive : ∀ j, s.dense j i ω = 0 ∨ |a.p j / a.x i| ≤ 1) :
    |sampled μ ξ s ω i| ≤ budget μ * B := by
  have hB := (hb ∅).1.trans (hb ∅).2
  have hD : |∑ j, a.p j / a.x i * (μ.neg j - μ.pos j) * s.dense j i ω| ≤
      (∑ j, (μ.pos j + μ.neg j)) * B := by
    rw [sum_mul]
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro j _
    have hg : |a.p j / a.x i * s.dense j i ω| ≤ B := by
      rcases hactive j with h | h
      · simpa [h] using hB
      · rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) h).trans ((s.h_dense j i).bound hb ω)
    have hm : |μ.neg j - μ.pos j| ≤ μ.pos j + μ.neg j := by
      rw [abs_le]
      constructor <;> linarith only [μ.pos_nn j, μ.neg_nn j]
    rw [mul_comm _ (μ.neg j - μ.pos j), mul_assoc, abs_mul]
    exact mul_le_mul hm hg (abs_nonneg _) (add_nonneg (μ.pos_nn j) (μ.neg_nn j))
  have hS : |ξ * ∑ X, μ.sparse X * s.sparse X i ω| ≤ (∑ X, μ.sparse X) * B := by
    rw [abs_mul, sum_mul]
    apply (mul_le_of_le_one_left (abs_nonneg _) hξ).trans
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro X _
    rw [abs_mul, abs_of_nonneg (μ.sparse_nn X)]
    exact mul_le_mul_of_nonneg_left ((s.h_sparse X i).bound hb ω) (μ.sparse_nn X)
  have hT : |μ.last * s.top i ω| ≤ μ.last * B := by
    rw [abs_mul, abs_of_nonneg μ.last_nn]
    exact mul_le_mul_of_nonneg_left ((s.h_top i).bound hb ω) μ.last_nn
  have hN := sum_nonneg (s := univ) (fun n _ => μ.normal_nn n)
  unfold sampled budget
  apply (abs_sub _ _).trans
  apply (add_le_add ((abs_add_le _ _).trans (add_le_add hD hS)) hT).trans
  linarith only [hB, mul_nonneg hN hB]

/-- Average the Algorithm 4 identity over an arbitrary finite collection
of histories and passes. The weights, probes and iterates may depend on
the history. No independence between passes or successive histories enters. -/
theorem history_pairing [Fintype I] {H K : Type*} [Fintype H] [Fintype K]
    (w : H → ℝ) (p : H → Ω → ℝ) (c : K → ℝ)
    (a : H → K → Grid I X D N) (μ : K → Dual X D N) (ξ : K → ℝ)
    (s : ∀ h k, Samples (p h) l f (a h k)) (hl : l.Nodup) :
    (∑ h, w h * ∑ ω, p h ω * ∑ k, c k *
      ∑ i, sampled (μ k) (ξ k) (s h k) ω i * ((a h k).o i - (a h k).x i)) =
    ∑ h, w h * ∑ k, c k * pairing (a h k) (μ k) (ξ k) := by
  apply sum_congr rfl
  intro h _
  apply congrArg (w h * ·)
  exact weighted_mean c (fun k ω =>
    ∑ i, sampled (μ k) (ξ k) (s h k) ω i * ((a h k).o i - (a h k).x i))
    _ (fun k => sampled_pairing (μ k) (ξ k) (s h k) hl)

end Probes
end Tight.Sampling



#print axioms Tight.Sampling.product_probabilities
#print axioms Tight.Sampling.ProductLaw.of_masses
#print axioms Tight.Sampling.partial_derivative
#print axioms Tight.Sampling.sampled_mean
#print axioms Tight.Sampling.history_pairing
#print axioms Tight.Sampling.Rounded.bound

#print axioms Tight.Sampling.sampled_bound
