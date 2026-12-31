import ExecLaw
import Partition

noncomputable section
namespace Tight.Exec
open Tight.Hardness Tight.Partition Tight.Greedy Finset

variable {I S : Type} [Fintype I] [Fintype S] [AddGroup S] [DecidableEq I] [DecidableEq S]
  {m n : ℕ} (e : Fin n ≃ Ground I S m) (H : I → Finset S)

def decode (U : Greedy.Sub n) : Query I S m := slices (U.map e.toEmbedding)

lemma decode_onto : Function.Surjective (decode e) := by
  intro q
  obtain ⟨A,hA⟩ := e.finsetCongr.surjective (encode q)
  exact ⟨A,by rw [decode,← Equiv.finsetCongr_apply,hA,slices_encode]⟩

def publicMat : Mat n where
  ind U := feasible H (decode e U)
  empty := by simpa [decode] using (partition_matroid H m).1
  down := by
    intro A B h hb
    exact (partition_matroid H m).2.1 _ _ (map_subset_map.mpr h) hb
  aug := by
    intro A B ha hb hlt
    obtain ⟨x,hx,hn,hi⟩ := (partition_matroid H m).2.2
      (A.map e.toEmbedding) (B.map e.toEmbedding) ha hb (by simpa using hlt)
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hx
    exact ⟨j,hj,fun hj' => hn (mem_map.mpr ⟨j,hj',rfl⟩),by
      rw [decode,map_insert]; exact hi⟩

def pubTest (A : Greedy.Sub n) : Bool := decide (∀ j,
    ((A.map e.toEmbedding).filter (fun x => x.1 = j)).card ≤ m * (H j).card)

lemma public_spec (A : Greedy.Sub n) :
    pubTest e H A = true ↔ (publicMat e H).ind A := by
  rw [pubTest,decide_eq_true_eq]
  exact (partition_iff H _).symm

lemma decode_sub {f : Query I S m → ℝ} (hf : valid f) :
    Compare.Submodular (f ∘ decode e) := by
  intro A B
  simp only [Function.comp_apply,decode,map_union,map_inter]
  exact (valid_on_subsets hf).1 _ _

end Tight.Exec
#print axioms Tight.Exec.publicMat
#print axioms Tight.Exec.decode_sub
