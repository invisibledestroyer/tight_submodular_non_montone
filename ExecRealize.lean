import ExecProfile
import ExecPartition

noncomputable section
namespace Tight.Exec
open Tight.Hardness Tight.Greedy Tight.Partition MatroidReview.Transcript MeasureTheory
variable {I S : Type} [Fintype I] [Nonempty I] [Fintype S] [AddGroup S]
    [DecidableEq I] [DecidableEq S] {m n : ℕ}
    (e : Fin n ≃ Ground I S m) (H : I → Finset S) (t : Policy) (d : ℕ)

def publicOracle (f : Query I S m → ℝ) : Env (Fin n) ℝ := ⟨pubTest e H,f ∘ decode e⟩

lemma instance_valid {f : Query I S m → ℝ} (hf : valid f) :
    Instance (publicMat e H) (publicOracle e H f) :=
  ⟨public_spec e H,decode_sub e hf,fun _ => hf.2 _⟩

def machine (w : Tape d) := compile (decode e) (pubTest e H) (t n) (List.ofFn w)
def work (f : Query I S m → ℝ) : ℝ :=
  ∫ w, (cost f (machine e H t d w):ℝ) ∂tapeLaw d

variable {c : ℝ} (hc : ∀ V u, (V,u) ∈ profile t → c * V ≤ u)
    (hfair : (t n).Fair)
    (hcoin : ∀ E, Instance (publicMat e H) E → (t n).Safe E coinRate d (publicMat e H).ind)
    {b : ℕ}
    (hval : ∀ E, Instance (publicMat e H) E → (t n).Safe E valueRate b (publicMat e H).ind)

include hc hfair hcoin hval in
theorem realizes : Achieves H m c (work e H t d) := by
  refine ⟨Tree (Query I S m) ℝ,Tape d,inferInstance,tapeLaw d,inferInstance,
    fun _ => treeStep,machine e H t d,?_⟩
  intro f hf
  have hi := instance_valid e H hf
  have hv := hval _ hi
  refine ⟨fun w => (cost f (machine e H t d w):ℝ),fun w => (run f (machine e H t d w)).2,
    Integrable.of_finite,Integrable.of_finite,rfl,?_,?_⟩
  · apply Filter.Eventually.of_forall
    intro w
    let T := machine e H t d w
    refine ⟨tests f T,run f T,tree_path f T,?_,?_,rfl⟩
    · obtain ⟨A,ha,he⟩ := (compile_path (f := f) (code := decode e) hv (List.ofFn w)).1
      change feasible H (run f T).1
      rw [← show decode e A = (run f T).1 from he]
      exact ha
    rw [tests_length]
    push_cast
    rfl
  intro q hq
  obtain ⟨A,rfl⟩ := decode_onto e q
  have he := compile_integral (f := f) (code := decode e) hfair (hcoin _ hi)
  exact (versus hc hi hv A hq).trans_eq he.symm

include hval in
theorem work_le {f : Query I S m → ℝ} (hf : valid f) : work e H t d f ≤ b := by
  have hv := hval _ (instance_valid e H hf)
  have hu (w : Tape d) : (cost f (machine e H t d w):ℝ) ≤ b :=
    Nat.cast_le.mpr (compile_path (f := f) (code := decode e) hv (List.ofFn w)).2
  have he := integral_mono (μ := tapeLaw d) Integrable.of_finite (integrable_const (b:ℝ)) hu
  simpa only [integral_const,probReal_univ,one_smul] using he

end Tight.Exec
#print axioms Tight.Exec.realizes
#print axioms Tight.Exec.work_le
