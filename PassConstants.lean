import PassCover
import GridDual

/-! Equations (3.5) and (3.6) use the dual returned by this pass's LP. -/
namespace Tight.FiniteLP.Mesh
variable (g : Mesh) {η : ℚ}

def pMin : ℚ := Finset.univ.inf'
    (show (Finset.univ : Finset (Fin g.d)).Nonempty from ⟨⟨0,g.hd⟩,Finset.mem_univ _⟩) g.p

lemma pMin_pos : 0 < g.pMin := (Finset.lt_inf'_iff _).mpr fun j _ => (g.hp j).1
lemma pMin_le (j : Fin g.d) : g.pMin ≤ g.p j := Finset.inf'_le _ (Finset.mem_univ j)

def Kpass := 1 + max (g.L:ℚ) (1/g.pMin)
def Rpass (η : ℚ) := 1 + g.B/η
def kpass (η : ℚ) := η/(10*g.B)
def nu (η : ℚ) := η/(100*g.Rpass η*(g.Kpass+1))

lemma B_pos : 0 < g.B := zero_lt_one.trans_le g.one_le_B
lemma L_pos : (0:ℚ) < g.L := by exact_mod_cast (by have := g.hL; omega : 0 < g.L)

lemma Kpass_L : (g.L:ℚ) ≤ g.Kpass - 1 := by
  rw [Kpass,add_sub_cancel_left]
  exact le_max_left _ _

lemma Kpass_dense (j : Fin g.d) : 1 ≤ (g.Kpass-1)*g.p j := by
  apply (div_le_iff₀ (g.hp j).1).mp
  rw [Kpass,add_sub_cancel_left]
  exact (div_le_div_of_nonneg_left zero_le_one g.pMin_pos (g.pMin_le j)).trans (le_max_right _ _)

lemma Kpass_pos : 0 < g.Kpass := by linarith only [g.Kpass_L,g.L_pos]

lemma Rpass_pos (he : 0 < η) : 0 < g.Rpass η := add_pos one_pos (div_pos g.B_pos he)
lemma kpass_pos (he : 0 < η) : 0 < g.kpass η := div_pos he (mul_pos (by norm_num) g.B_pos)
lemma nu_pos (he : 0 < η) : 0 < g.nu η :=
  div_pos he (mul_pos (mul_pos (by norm_num) (g.Rpass_pos he)) (add_pos g.Kpass_pos one_pos))

def admissibleM (η : ℚ) (c : Cutoff) (M : ℕ) : Prop :=
  0 < M ∧ (∀ i, (g.p i).den ∣ M) ∧ 2*g.L ≤ M ∧ 1/(c:ℚ) < M ∧
    g.Kpass / ((M:ℚ)-g.L) ≤ g.kpass η ∧ (g.L:ℚ)/M ≤ g.nu η

instance (η : ℚ) (c : Cutoff) (n : ℕ) : Decidable (g.admissibleM η c n) := by
  unfold admissibleM
  infer_instance

lemma exists_M (he : 0 < η) (c : Cutoff) : ∃ M : ℕ, g.admissibleM η c M := by
  obtain ⟨n,hn⟩ := exists_nat_gt (max (max (2*(g.L:ℚ)) (1/(c:ℚ)))
    (max ((g.L:ℚ)+g.Kpass/g.kpass η) ((g.L:ℚ)/g.nu η)))
  let M := g.dens.multiple n
  have hm : (n:ℚ) ≤ M := by exact_mod_cast g.dens.multiple_ge n
  obtain ⟨hl,hr⟩ := max_lt_iff.mp (hn.trans_le hm)
  obtain ⟨h₂,hc⟩ := max_lt_iff.mp hl
  obtain ⟨hk,hu⟩ := max_lt_iff.mp hr
  have hp : (0:ℚ) < M := by linarith only [h₂,g.L_pos]
  have hd : 0 < (M:ℚ)-g.L := by linarith only [h₂,g.L_pos]
  refine ⟨M,by exact_mod_cast hp,g.dens.integral_multiple n,by exact_mod_cast h₂.le,hc,?_,?_⟩
  · rw [div_le_iff₀ hd,mul_comm,← div_le_iff₀ (g.kpass_pos he)]
    linarith only [hk]
  rw [div_le_iff₀ hp,mul_comm,← div_le_iff₀ (g.nu_pos he)]
  exact hu.le

def colors (he : 0 < η) (c : Cutoff) := Nat.find (g.exists_M he c)

lemma colors_spec (he : 0 < η) (c : Cutoff) : g.admissibleM η c (g.colors he c) :=
  Nat.find_spec (g.exists_M he c)

lemma least_colors (he : 0 < η) (c : Cutoff) {n : ℕ} (hn : g.admissibleM η c n) :
    g.colors he c ≤ n := Nat.find_min' (g.exists_M he c) hn

lemma next_lt (he : 0 < η) (c : Cutoff) : 1/(g.colors he c:ℚ) < (c:ℚ) := by
  have h := g.colors_spec he c
  rw [div_lt_iff₀ (by exact_mod_cast h.1 : (0:ℚ) < g.colors he c),mul_comm,
    ← div_lt_iff₀ c.property.1]
  exact h.2.2.2.1

def nextCut (he : 0 < η) (c : Cutoff) : Cutoff :=
  ⟨1/(g.colors he c:ℚ),div_pos one_pos (by exact_mod_cast (g.colors_spec he c).1),
    (g.next_lt he c).trans c.property.2⟩

end Tight.FiniteLP.Mesh
#print axioms Tight.FiniteLP.Mesh.colors_spec
#print axioms Tight.FiniteLP.Mesh.least_colors
#print axioms Tight.FiniteLP.Mesh.next_lt
