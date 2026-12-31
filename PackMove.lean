import PackMixture

namespace Tight.Packing
open Tight.Sampling
variable {I : Type} [DecidableEq I] {P : Finset I → Prop}

def shrink (t : ℚ) (L : Mixture I) : Mixture I := L.map fun z => ((1-t)*z.1,z.2)

def move (t : ℚ) (L : Mixture I) (A : Finset I) : Mixture I := (t,A)::shrink t L

lemma total_shrink (t : ℚ) (L : Mixture I) : total (shrink t L) = (1-t)*total L := by
  induction L with
  | nil => simp [shrink,total]
  | cons z L ih =>
    rcases z with ⟨a,A⟩
    change total (((1-t)*a,A)::shrink t L) = _
    rw [total,total,ih,mul_add]

lemma coord_shrink (t : ℚ) (L : Mixture I) (e : I) :
    coord (shrink t L) e = (1-t)*coord L e := by
  induction L with
  | nil => simp [shrink,coord]
  | cons z L ih =>
    rcases z with ⟨a,A⟩
    change coord (((1-t)*a,A)::shrink t L) e = _
    rw [coord,coord,ih,mul_add]
    split <;> simp

lemma move_ok {t : ℚ} (ht : 0 < t) (hu : t < 1) {L : Mixture I} (h : Valid P L)
    (hL : total L = 1) {A : Finset I} (ha : P A) :
    Valid P (move t L A) ∧ total (move t L A) = 1 := by
  rw [move,valid_cons,total,total_shrink,hL]
  refine ⟨⟨ht,ha,?_⟩,by ring⟩
  intro z hz
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
  exact ⟨mul_pos (sub_pos.mpr hu) (h y hy).1,(h y hy).2⟩

lemma move_length (t : ℚ) (L : Mixture I) (A : Finset I) :
    (move t L A).length = L.length + 1 := by simp [move,shrink]

lemma move_vector {n : ℕ} (t : ℚ) (L : Mixture (Fin n)) (A : Finset (Fin n)) :
    vector (move t L A) = Outer.mix (vector L) (Greedy.vertex A) t := by
  funext e
  rw [move,vector_cons]
  change (t:ℝ)*Greedy.vertex A e + (coord (shrink t L) e:ℝ) =
    (coord L e:ℝ) + (t:ℝ)*(Greedy.vertex A e - (coord L e:ℝ))
  rw [coord_shrink,Rat.cast_mul,Rat.cast_sub,Rat.cast_one]
  ring

end Tight.Packing
#print axioms Tight.Packing.move_vector
#print axioms Tight.Packing.move_ok
