import CertUpper
import PassBuild

/-! A single enumeration of pairs of descriptions suffices. The width test is
entirely rational. Termination is independent of the later soundness argument
for the lower endpoint. -/
namespace Tight.Search
open Tight.FiniteLP Tight.Certificate

structure Output where
  η : ℚ
  grids : List Mesh
  upper : ℚ

def Output.lower (out : Output) := lowerValue out.η out.grids

abbrev Code := Description × UpperCode

def inspectPair (ε : ℚ) (a : Description) (b : UpperCode) : Option Output := do
  let gs ← decodeLower a
  let u ← decodeUpper b
  if u - lowerValue a.1 gs ≤ ε then some ⟨a.1,gs,u⟩ else none

def trial (ε : ℚ) (k : ℕ) : Option Output :=
  (Encodable.decode k : Option Code).bind (fun z => inspectPair ε z.1 z.2)

variable {ε : ℚ} {out : Output} {k : ℕ}

theorem trial_sound (h : trial ε k = some out) :
    LowerValid out.η out.grids ∧ C ≤ (out.upper:ℝ) ∧ out.upper - out.lower ≤ ε := by
  rw [trial,Option.bind_eq_some_iff] at h
  obtain ⟨⟨a,b⟩,_,h⟩ := h
  change inspectPair ε a b = some out at h
  unfold inspectPair at h
  cases hl : decodeLower a with
  | none => simp [hl] at h
  | some gs =>
    cases hu : decodeUpper b with
    | none => simp [hl,hu] at h
    | some u =>
      rw [hl] at h
      change ((decodeUpper b).bind fun t =>
        if t - lowerValue a.1 gs ≤ ε then some ⟨a.1,gs,t⟩ else none) = some out at h
      rw [hu] at h
      change (if u - lowerValue a.1 gs ≤ ε then some ⟨a.1,gs,u⟩ else none) = some out at h
      split at h
      · rename_i hw
        cases h
        exact ⟨decode_sound hl,upper_sound hu,hw⟩
      contradiction

theorem stops (he : 0 < ε) : ∃ k, (trial ε k).isSome = true := by
  have he' : (0:ℝ) < ε := by exact_mod_cast he
  obtain ⟨a,gs,hg,hl⟩ := near_description (show 0 < (ε:ℝ)/2 by positivity)
  obtain ⟨b,u,hb,hu⟩ := upper_near (show C < C+(ε:ℝ)/2 by linarith)
  have hw : u - lowerValue a.1 gs ≤ ε := by
    have h : (u:ℝ) - (lowerValue a.1 gs:ℝ) ≤ (ε:ℝ) := by linarith only [hl,hu]
    exact_mod_cast h
  refine ⟨Encodable.encode (α := Code) (a,b),?_⟩
  rw [trial,Encodable.encodek]
  change (inspectPair ε a b).isSome = true
  simp [inspectPair,hg,hb,sub_le_iff_le_add.mp hw]

def stage (he : 0 < ε) : ℕ := Nat.find (stops he)

def run (he : 0 < ε) : Output :=
  (trial ε (stage he)).get (Nat.find_spec (stops he))

theorem run_eq (he : 0 < ε) : trial ε (stage he) = some (run he) :=
  (Option.some_get (Nat.find_spec (stops he))).symm

theorem first_success (he : 0 < ε) {m : ℕ} (hm : m < stage he) : trial ε m = none :=
  Option.not_isSome_iff_eq_none.mp (Nat.find_min (stops he) hm)

theorem run_spec (he : 0 < ε) :
    let a := run he
    LowerValid a.η a.grids ∧ C ≤ (a.upper:ℝ) ∧ a.upper - a.lower ≤ ε ∧
      C - (ε:ℝ) ≤ a.lower := by
  obtain ⟨h,hc,hw⟩ := trial_sound (run_eq he)
  have h' : ((run he).upper:ℝ) - ((run he).lower:ℝ) ≤ (ε:ℝ) := by exact_mod_cast hw
  exact ⟨h,hc,hw,by linarith only [hc,h']⟩

end Tight.Search
#print axioms Tight.Search.stops
#print axioms Tight.Search.run_spec
