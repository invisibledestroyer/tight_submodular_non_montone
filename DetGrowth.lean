import DeterministicFinite

/-! Separating the polynomial work from the two exponential factors
of the exact finite implementation. These estimates concern requests. -/
namespace Tight.Exec

def ExpMajor (b : ℕ) (f : ℕ → ℕ) :=
  ∃ g, Major g ∧ ∀ n, f n ≤ b^n * g n

namespace ExpMajor
variable {b : ℕ} {f g : ℕ → ℕ}

lemma lift (hb : 0 < b) (hf : Major f) : ExpMajor b f :=
  ⟨f,hf,fun n => Nat.le_mul_of_pos_left _ (pow_pos hb n)⟩

lemma power {d : ℕ} (hd : d ≤ b) : ExpMajor b (fun n => d^n) :=
  ⟨_,Major.const 1,fun n => by rw [mul_one]; exact Nat.pow_le_pow_left hd n⟩

lemma add (hf : ExpMajor b f) (hg : ExpMajor b g) : ExpMajor b (fun n => f n + g n) := by
  obtain ⟨r,hr,h⟩ := hf
  obtain ⟨s,hs,k⟩ := hg
  exact ⟨_,hr.add hs,fun n => by rw [mul_add]; exact Nat.add_le_add (h n) (k n)⟩

lemma right (hf : ExpMajor b f) (hg : Major g) : ExpMajor b (fun n => f n * g n) := by
  obtain ⟨r,hr,h⟩ := hf
  exact ⟨_,hr.mul hg,fun n => by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (h n)⟩

lemma left (hg : ExpMajor b g) (hf : Major f) : ExpMajor b (fun n => f n * g n) := by
  obtain ⟨r,hr,h⟩ := hg
  exact ⟨_,hf.mul hr,fun n => by rw [mul_left_comm]; exact Nat.mul_le_mul_left _ (h n)⟩

lemma sum {J : Type} [Fintype J] (g : J → ℕ → ℕ) (hg : ∀ j, ExpMajor b (g j)) :
    ExpMajor b (fun n => ∑ j, g j n) := by
  choose r hr h using hg
  refine ⟨_,Major.sum r hr,fun n => ?_⟩
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => h j n
end ExpMajor

open FiniteLP Major DetOuter
variable (s : Stage) {b : ℕ} (w : Rate)

lemma tape_charge (hb : 2*s.levelDen ≤ b) :
    ExpMajor b (s.tapeLimits.charge w) := by
  have hp := s.levelDen_pos
  have h : 0 < b := by omega
  have ht : ExpMajor b (fun n => Fintype.card (s.Tapes n)) := by
    simp_rw [s.tapes_size]
    exact ExpMajor.power (by omega)
  have hu : ExpMajor b (fun n => Fintype.card (s.Tapes n)*Fintype.card (Finset (s.Color n))) :=
    ht.right s.major_searchColors.2
  have ho := hu.left (const (Fintype.card s.g.Diag))
  have htable : ExpMajor b (fun n => s.tableCost w n (Fintype.card (s.Tapes n))) :=
    ((ExpMajor.lift h (s.major_resCost w)).add
      ((ho.right (const w.value)).add (ho.right (const w.value)))).left
        (s.major_moves s.major_searchColors.1)
  have hprice : ExpMajor b (fun n => s.nodePricesCost n (Fintype.card (s.Tapes n)) w) :=
    ((hu.right (const w.value)).left (size.add (const 1))).left (const _)
  have hdir : ExpMajor b (fun n => s.dirCost w n (Fintype.card (s.Tapes n))) :=
    ((ho.right (const _)).left size).add ((hu.right (const _)).left size)
  have hc : ExpMajor b (fun n => DetRound.compareCost
      (Fintype.card (s.Tapes n)*Fintype.card (Finset (s.Color n))) n w) := by
    have he : (fun n => DetRound.compareCost
        (Fintype.card (s.Tapes n)*Fintype.card (Finset (s.Color n))) n w) =
        fun n => 2*((2*s.levelDen)^n * Fintype.card (Finset (s.Color n)) * w.value) := by
      funext n
      rw [DetRound.compareCost,s.tapes_size,mul_pow]
      ac_rfl
    rw [he]
    exact (((ExpMajor.power hb).right s.major_searchColors.2).right (const _)).left (const _)
  have hz : Major (fun n => s.M+n-1) := ((const s.M).add size).le fun n => Nat.sub_le _ _
  have hm := (ExpMajor.lift h ((const w.test).add (size.mul (const (w.test+w.test))))).add hc
  have hr := (ExpMajor.lift h (s.major_packingCost w)).add ((hm.left size).left hz)
  exact htable.add (hprice.add (hdir.add
    ((hr.add (ExpMajor.lift h (const (w.value+w.value)))).left (const s.g.diags.length))))

lemma outer_charge {d : Limits} (η : ℚ) (hb : 0 < b) (hc : ExpMajor b (d.charge w)) :
    ExpMajor b (cost d η w) := by
  have hs : Major (DetOuter.ticks d η) := ((size.pow 3).ceil (4*d.scale/η)).le
    (by intro n; simp [DetOuter.ticks])
  have ht := size.mul (const w.test)
  have hu := (size.add (const 1)).mul (const w.value)
  have hp := ((const 4).mul (hs.pow 2)).mul ht
  exact (ExpMajor.lift hb ht).add ((ExpMajor.lift hb hu).add
    ((hc.add (ExpMajor.lift hb (hp.add (const (w.value+w.value))))).left (hs.pow 2)))
end Tight.Exec

namespace Tight.Final
open Tight.FiniteLP Tight.Exec Tight.Exec.DetOuter Tight.Certificate
variable {ε : ℚ} (he : 0 < ε)

def tapeBase : ℕ :=
  let h := (Search.run_spec he).1
  1 + Finset.univ.sup fun j => 2*(h.pass j).levelDen

theorem finite_growth (w : Rate) :
    ∃ p : Polynomial ℕ, ∀ n, finiteBudget he w n ≤ (tapeBase he)^n * p.eval n := by
  let h := (Search.run_spec he).1
  have hb : 0 < tapeBase he := by unfold tapeBase; exact Nat.add_pos_left one_pos _
  have hs (j) := tape_charge (h.pass j) w (b := tapeBase he)
    ((Finset.le_sup (f := fun i => 2*(h.pass i).levelDen) (Finset.mem_univ j)).trans
      (Nat.le_add_left _ 1))
  have hc := ExpMajor.sum (fun j => (h.pass j).tapeLimits.charge w) hs
  have hd : ExpMajor (tapeBase he) ((total (fun j => (h.pass j).tapeLimits)).charge w) :=
    (hc.add (ExpMajor.lift hb (Major.const (w.value+w.value)))).left (Major.const _)
  obtain ⟨g,⟨p,hp⟩,hg⟩ := outer_charge w (Search.run he).η hb hd
  exact ⟨p,fun n => (hg n).trans (Nat.mul_le_mul_left _ (hp n))⟩
end Tight.Final
#print axioms Tight.Final.finite_growth
