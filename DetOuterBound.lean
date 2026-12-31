import DetOuterPlay

namespace Tight.Exec.DetOuter
open Tight.FiniteLP Tight.Packing Tight.Greedy Tight.Outer Tight.MatroidRun

variable {n : ℕ} {d : Limits} {η : ℚ} {E : Env (Fin n) ℝ} {M : Mat n}
    {cmp : ℝ → ℝ → Bool} {call : CompareCode ℝ n}
    {O : Greedy.Sub n} {w : Rate} {B α : ℝ}

theorem ticks_spec (hd : 0 < d.scale) (hη : 0 < η) (hn : 0 < n) :
    0 < ticks d η n ∧ 4*(d.scale:ℝ)*(n:ℝ)^3 ≤ ticks d η n * (η:ℝ) := by
  refine ⟨Nat.ceil_pos.mpr (by positivity),?_⟩
  have h : 4*d.scale*(n:ℚ)^3 ≤ ticks d η n * η := by
    rw [← div_le_iff₀ hη,← div_mul_eq_mul_div]
    exact Nat.le_ceil _
  exact_mod_cast h

lemma pay_scale (hd : 0 < d.scale) (hη : 0 < η) (hn : 0 < n) (hb : 0 < B)
    {V : ℝ} (hv : B ≤ V) :
    0 < size d n B ∧ 3*size d n B*n ≤ 2*ticks d η n*(η:ℝ)*V := by
  have hp : (0:ℝ) < d.scale := by exact_mod_cast hd
  have h := (ticks_spec hd hη hn).2
  unfold size
  refine ⟨by positivity,?_⟩
  have hV := hb.trans_le hv
  linarith only [mul_le_mul_of_nonneg_right h hV.le,
    mul_le_mul_of_nonneg_left hv (show 0 ≤ (d.scale:ℝ)*(n:ℝ)^3 by positivity),
    show 0 ≤ (d.scale:ℝ)*(n:ℝ)^3*V by positivity]

theorem optimize_safe (ht : ∀ U, E.test U = true ↔ M.ind U)
    (hc : ∀ x y, cmp x y = true ↔ x ≤ y) (ho : M.ind O)
    (hd : 0 < d.scale) (hη : 0 < η) (hn : 0 < n) (hb : 0 < B)
    (hv : B ≤ E.value O)
    (hloc : ∀ u : Point (Fin n), Hull M u.real →
      (call u B).Safe E w (d.charge w n) (Pointwise M E O (size d n B) α u)) :
    let s := ticks d η n
    (play cmp call s (size d n B) B (s^2) (startMix n)).Safe E w
      (s^2*stepCost (d.charge w n) w n s)
      (fun I => M.ind I ∧ (α-(η:ℝ))*E.value O ≤ E.value I) := by
  intro s
  have hs := (ticks_spec hd hη hn).1
  obtain ⟨hk,hp⟩ := pay_scale hd hη hn hb hv
  apply (play_safe ht hc ho hs hk hloc (s^2) (start_reach M)).mono le_rfl
  rintro I ⟨hi,h⟩
  refine ⟨hi,?_⟩
  have hD : sq (vector (startMix n)) (Greedy.vertex O) ≤ n :=
    diameter (Greedy.region M) (start_reach M).hull (Hull.point ho)
  have hs' : 0 < (s:ℝ) := by exact_mod_cast hs
  rw [Nat.cast_pow,potential] at h
  apply le_of_mul_le_mul_left _ (show 0 < 2*(s:ℝ)*s^2 by positivity)
  change 3*size d n B*n ≤ 2*(s:ℝ)*(η:ℝ)*E.value O at hp
  linarith only [h,mul_le_mul_of_nonneg_left hp (pow_two_nonneg (s:ℝ)),
    mul_le_mul_of_nonneg_left hD (show 0 ≤ size d n B*(s:ℝ)^2 by positivity)]

/-- The oracle implementation obligations for a comparison subroutine.
Only positive-size nontrivial instances occur after loop masking.
The benchmark O and matroid M do not occur in the program inputs. -/
structure Correct (d : Limits) (α : ℝ) (p : Code ℝ) : Prop where
  positive : 0 < d.scale
  pure : ∀ n u x, (p n u x).Pure
  local_bound : ∀ (n : ℕ) (M : Mat n) (E : Env (Fin n) ℝ) (O : Greedy.Sub n)
    (B : ℝ), Instance M E → M.ind O → (∀ U, M.ind U → E.value U ≤ E.value O) →
    0 < n → 0 < B → B = baseValue E.value → B ≤ E.value O →
    (∀ U, E.value U ≤ n*B) → ∀ (w : Rate) (u : Point (Fin n)), Hull M u.real →
    (p n u B).Safe E w (d.charge w n) (Pointwise M E O (size d n B) α u)

structure Spec (d : Limits) (α : ℝ) (p : Code ℝ) : Prop extends Correct d α p where
  major : ∀ w, Major (d.charge w)

variable {p : Code ℝ} (h : Correct d α p) (hη : 0 < η)
    (hc : ∀ x y, cmp x y = true ↔ x ≤ y) (hi : Instance M E)
    (ho : M.ind O) (opt : ∀ U, M.ind U → E.value U ≤ E.value O)

include h hη hc hi ho opt in
theorem body_safe (hn : 0 < n) (hB : baseValue E.value ≤ E.value O) (w : Rate) :
    (body cmp (p n) d η).Safe E w
      ((n+1)*w.value + (ticks d η n)^2*stepCost (d.charge w n) w n (ticks d η n))
      (fun I => M.ind I ∧ (α-(η:ℝ))*E.value O ≤ E.value I) := by
  have he := base_safe hc E w (List.finRange n)
  rw [List.length_finRange,base_full E (full_range n)] at he
  apply he.bind
  rintro _ rfl
  have hu := full_domain E.value hn hi.sub (hi.nn ∅)
  split
  · rename_i hz
    have hz' := (hu O).trans (mul_nonpos_of_nonneg_of_nonpos
      (Nat.cast_nonneg _) ((hc _ _).mp hz))
    rw [Prog.Safe,le_antisymm hz' (hi.nn O),mul_zero]
    exact ⟨M.empty,hi.nn _⟩
  rename_i hx
  have hb := lt_of_not_ge (mt (hc _ _).mpr hx)
  exact optimize_safe hi.tested hc ho h.positive hη hn hb hB
    (h.local_bound n M E O _ hi ho opt hn hb rfl hB hu w)

include h hη hc hi ho opt in
theorem run_safe (ha : α ≤ 1) (w : Rate) :
    (run cmp (p n) d η).Safe E w (cost d η w n)
      (fun I => M.ind I ∧ (α-(η:ℝ))*E.value O ≤ E.value I) := by
  rw [run]
  split
  · rename_i he
    have hO : O = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero
      ((Finset.card_le_univ O).trans_eq ((Fintype.card_fin n).trans he)))
    rw [Prog.Safe,hO]
    exact ⟨M.empty,mul_le_of_le_one_left (hi.nn _)
      ((sub_le_self _ (show (0:ℝ) ≤ η by exact_mod_cast hη.le)).trans ha)⟩
  rename_i hne
  let l := List.finRange n
  let D := mask E (alive E l)
  have hD : Instance M D := ⟨hi.tested,mask_sub hi.sub _,fun _ => hi.nn _⟩
  have he (A) (hA : M.ind A) : D.value A = E.value A :=
    mask_ind hi.tested (full_range n) hA
  have hopt (A) (hA : M.ind A) : D.value A ≤ D.value O := by
    rw [he A hA,he O ho]
    exact opt A hA
  have hbase : baseValue D.value ≤ D.value O :=
    (mask_base hi.tested l opt).trans_eq (he O ho).symm
  have ht := detect_safe E w l
  rw [show l.length = n by simp [l]] at ht
  apply ht.bind
  rintro _ rfl
  rw [Prog.masked_safe]
  apply (body_safe h hη hc hD ho hopt (Nat.pos_of_ne_zero hne) hbase w).mono le_rfl
  rintro I ⟨hI,hv⟩
  rw [he O ho,he I hI] at hv
  exact ⟨hI,hv⟩

end Tight.Exec.DetOuter
#print axioms Tight.Exec.DetOuter.optimize_safe
#print axioms Tight.Exec.DetOuter.run_safe
