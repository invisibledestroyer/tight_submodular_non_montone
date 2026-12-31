import WalkTree
import WalkRoom

namespace Tight.GridRound
open Finset Exec
variable {V I R : Type} [DecidableEq V] [Fintype V] [Encodable V]
    {q k b : ℕ} {r : Finset V → ℕ} {ok : StateOK V} {val : Value V}
    {env : Env I R} {w : Rate} {next : Step I R V}

def ValidStep (next : Step I R V) (env : Env I R) (w : Rate) (b : ℕ)
    (r : Finset V → ℕ) (q k : ℕ) (ok : StateOK V) (val : Value V) :=
  ∀ z S E i j, ok z S → Zone r q z E → Room q k z S E → GoodPair E S i j →
    (next z S E i j).Safe env w b (Advance r q ok val z S E)

lemma empty_walk (n : ℕ) (z : V → ℕ) (S : Finset V) :
    walk next n z S ∅ = .done (z,S) := by
  cases n
  · rfl
  have hn : choosePair ∅ S = none := by
    unfold choosePair
    exact List.find?_eq_none.mpr (by simp)
  rw [walk,hn]

lemma walk_safe (hs : ValidStep next env w b r q k ok val) (hd : ∀ A, q ∣ r A)
    (n : ℕ) (z : V → ℕ) (S E : Finset V)
    (hok : ok z S) (he : Zone r q z E) (hr : Room q k z S E) (hn : E.card ≤ n) :
    (walk next n z S E).Safe env w (work E.card*b) (Complete q ok val z S E) := by
  induction n generalizing z S E with
  | zero =>
    have hE := card_eq_zero.mp (Nat.eq_zero_of_le_zero hn)
    subst E
    exact ⟨hok,le_rfl,Local.refl,by simp⟩
  | succ n ih =>
    rcases E.eq_empty_or_nonempty with rfl | hE
    · rw [empty_walk]
      exact ⟨hok,le_rfl,Local.refl,by simp⟩
    obtain ⟨i,j,hp,hij⟩ := choosePair_spec (he.two hd hE) hr.1
    rw [walk,hp]
    have hpos : 1 ≤ work E.card := by
      have := card_pos.mpr hE
      unfold work
      omega
    have hb : b + (work E.card-1)*b = work E.card*b := by
      rw [Nat.sub_mul,one_mul,Nat.add_sub_of_le (Nat.le_mul_of_pos_left b hpos)]
    rw [← hb]
    apply (hs z S E i j hok he hr hij).bind
    intro f hf
    obtain ⟨ha,hb',hc⟩ := hf.parts.sizes
    have hbud : work f.small.card*b + work f.large.card*b ≤ (work E.card-1)*b := by
      rw [← add_mul]
      exact Nat.mul_le_mul_right _ (by omega)
    apply Prog.Safe.mono (Q := Complete q ok val z S E) _ hbud (fun _ => id)
    apply (ih f.point f.marked f.small hf.valid hf.parts.first
      (hr.left hf.frame hf.count hf.parts) (by omega)).bind
    intro a ga
    apply (ih a.1 a.2 f.large ga.valid (hf.parts.second ga.frame)
      (hr.right hf.frame hf.count hf.parts ga.frame ga.done) (by omega)).mono le_rfl
    intro v gv
    exact ⟨gv.valid,hf.gain.trans (ga.gain.trans gv.gain),
      hf.frame.trans ((ga.frame.mono hf.parts.sub.1).trans (gv.frame.mono hf.parts.sub.2)),
      hf.parts.finish ga.frame gv.frame ga.done gv.done⟩

end Tight.GridRound
#print axioms Tight.GridRound.walk_safe
