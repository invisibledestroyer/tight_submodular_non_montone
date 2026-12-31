import GridThreshold

namespace Tight.FiniteLP

structure Densities where
  d : ℕ
  p : Fin d → ℚ
  hd : 1 ≤ d
  hp : ∀ j, 0 < p j ∧ p j < 1

def Mesh.dens (g : Mesh) : Densities := ⟨g.d,g.p,g.hd,g.hp⟩

namespace Densities
variable (P : Densities)

def den : ℕ := ∏ j, (P.p j).den

lemma dvd_den (j : Fin P.d) : (P.p j).den ∣ P.den :=
  Finset.dvd_prod_of_mem (fun j => (P.p j).den) (Finset.mem_univ j)

lemma den_pos : 0 < P.den := Finset.prod_pos fun _ _ => Rat.den_pos _

def multiple (n : ℕ) := n * P.den

lemma multiple_ge (n : ℕ) : n ≤ P.multiple n :=
  Nat.le_mul_of_pos_right n P.den_pos

lemma integral_multiple (n : ℕ) (j : Fin P.d) : (P.p j).den ∣ P.multiple n :=
  (P.dvd_den j).trans (dvd_mul_left _ _)

/-- Construct a grid satisfying independent lower bounds on L and m. -/
def beyond (l n : ℕ) : Mesh where
  d := P.d
  p := P.p
  L := max 2 l
  m := P.multiple (max 2 n)
  hd := P.hd
  hp := P.hp
  hL := le_max_left _ _
  hm := (le_max_left _ _).trans (P.multiple_ge _)
  integral := P.integral_multiple _

lemma cofinal (l n : ℕ) :
    (P.beyond l n).dens = P ∧ l ≤ (P.beyond l n).L ∧ n ≤ (P.beyond l n).m :=
  ⟨rfl,le_max_right _ _,(le_max_right _ _).trans (P.multiple_ge _)⟩

def rate : ℚ := (P.beyond 2 2).minRate

lemma rate_pos : (0:ℝ) < P.rate := (P.beyond 2 2).minRate_pos
lemma rate_half : (P.rate:ℝ) ≤ 1/2 := (P.beyond 2 2).minRate_half

theorem prepared {η : ℝ} (he : 0 < η) (he' : η < 1/8) (hs : 3*η ≤ P.rate) :
    ∃ E : ℝ, 0 < E ∧ ∀ B : ℝ, 2 < B → ∀ κ ε : ℝ, 0 < κ → 0 < ε →
      ∃ (σ : ℝ) (L₀ m₀ : ℕ), 0 < σ ∧ ∀ g : Mesh, g.dens = P →
        L₀ ≤ g.L → m₀ ≤ g.m → g.Ready P.rate η σ B κ ε E := by
  obtain ⟨E,hE,h⟩ := Mesh.prepared P.d P.rate_pos he he' hs
  refine ⟨E,hE,?_⟩
  intro B hB κ ε hk hε
  obtain ⟨σ,L,m,hσ,hg⟩ := h B hB κ ε hk hε
  refine ⟨σ,L,m,hσ,?_⟩
  intro g hd
  subst P
  exact hg g rfl le_rfl

end Densities
end Tight.FiniteLP

#print axioms Tight.FiniteLP.Densities.cofinal
#print axioms Tight.FiniteLP.Densities.prepared
