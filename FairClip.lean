import FairBitsOrder

/-! Monotone tail handling for a lattice vector, an increasing score
threshold (the negative of the original threshold), and one tie bit.
The two exceptional events are exchanged by sign reversal. -/
namespace Tight.Fair
open Finset
variable {I J T : Type} [DecidableEq I] [Fintype I] [Fintype J]

def tailEvent (L : ℕ) (y : J → ℤ) : Prop :=
  L * Fintype.card J < ∑ j, (y j).toNat

instance (L : ℕ) (y : J → ℤ) : Decidable (tailEvent L y) := by
  unfold tailEvent
  infer_instance

def clip (L : ℕ) (A : (J → ℤ) → T → Finset I)
    (v : (J → ℤ) × T × Bool) : Finset I :=
  if tailEvent L v.1 then
    if tailEvent L (-v.1) then (if v.2.2 then univ else ∅) else univ
  else if tailEvent L (-v.1) then ∅ else A v.1 v.2.1

def clipFlip (r : T → T) (v : (J → ℤ) × T × Bool) : (J → ℤ) × T × Bool :=
  (-v.1,r v.2.1,!v.2.2)

theorem tailEvent_mono (L : ℕ) {x y : J → ℤ} (h : x ≤ y) :
    tailEvent L x → tailEvent L y :=
  fun hx => lt_of_lt_of_le hx (sum_le_sum fun j _ => Int.toNat_le_toNat (h j))

variable (L : ℕ) (A : (J → ℤ) → T → Finset I)

omit [DecidableEq I] in
theorem clip_inner (v : (J → ℤ) × T × Bool)
    (hp : ¬ tailEvent L v.1) (hn : ¬ tailEvent L (-v.1)) :
    clip L A v = A v.1 v.2.1 := by simp [clip,hp,hn]

omit [DecidableEq I] in
theorem clip_outer (v : (J → ℤ) × T × Bool)
    (h : tailEvent L v.1 ∨ tailEvent L (-v.1)) :
    clip L A v = ∅ ∨ clip L A v = univ := by
  unfold clip
  split_ifs <;> simp_all

theorem clip_flip (r : T → T) (ha : ∀ y t, A (-y) (r t) = (A y t)ᶜ)
    (v : (J → ℤ) × T × Bool) :
    clip L A (clipFlip r v) = (clip L A v)ᶜ := by
  rcases v with ⟨y,t,b⟩
  by_cases hp : tailEvent L y <;> by_cases hn : tailEvent L (-y) <;>
    cases b <;> simp [clip,clipFlip,hp,hn,ha]

omit [Fintype J] in
lemma clipFlip_involutive {r : T → T} (hr : Function.Involutive r) :
    Function.Involutive (clipFlip (J := J) r) := by
  rintro ⟨y,t,b⟩
  simp [clipFlip,hr t]

omit [DecidableEq I] in
theorem clip_mono [Preorder T] (hA : Monotone (fun p : (J → ℤ) × T => A p.1 p.2)) :
    Monotone (clip L A) := by
  intro v w h
  have hp := tailEvent_mono L h.1
  have hn := tailEvent_mono L (neg_le_neg h.1)
  by_cases pv : tailEvent L v.1
  · by_cases nw : tailEvent L (-w.1)
    · by_cases bv : v.2.2 = true
      · have bw := Bool.le_iff_imp.mp h.2.2 bv
        simp [clip,pv,hp pv,nw,hn nw,bv,bw]
      simp [clip,pv,hp pv,nw,hn nw,bv]
    simp [clip,hp pv,nw]
  by_cases nv : tailEvent L (-v.1)
  · simp [clip,pv,nv]
  have nw : ¬tailEvent L (-w.1) := mt hn nv
  by_cases pw : tailEvent L w.1
  · simp [clip,pw,nw]
  rw [clip_inner L A v pv nv,clip_inner L A w pw nw]
  exact hA (show (v.1,v.2.1) ≤ (w.1,w.2.1) from ⟨h.1,h.2.1⟩)

end Tight.Fair
#print axioms Tight.Fair.clip_inner
#print axioms Tight.Fair.clip_outer
#print axioms Tight.Fair.clip_flip
#print axioms Tight.Fair.clip_mono
