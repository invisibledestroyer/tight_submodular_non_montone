import ExecMajor

namespace Tight.Exec
open Tight.FiniteLP Tight.Packing Major
variable {η : ℚ} {gs : List Mesh} (h : LowerValid η gs)

lemma major_ticks : Major (ticks h) := by
  refine ((size.pow 2).ceil (4*h.scaleQ/η)).le ?_
  intro n
  simp [ticks,div_mul_eq_mul_div]

structure Rates (r : ℕ → Rate) : Prop where
  test : Major (fun n => (r n).test)
  value : Major (fun n => (r n).value)
  coin : Major (fun n => (r n).coin)

variable {r : ℕ → Rate} (hr : Rates r)
include hr

lemma major_probe (s : Stage) : Major (fun n => s.probeCost (r n) n) := by
  have ht := (size.mul hr.coin).add (hr.value.add hr.value)
  exact (((const (Fintype.card s.g.Dense)).mul ht).add
    ((const (Fintype.card s.g.Diag)).mul ht)).add ((size.mul hr.coin).add ht)

lemma major_unit : Major (fun n => h.unitCost (r n) n) :=
  (const gs.length).mul (Major.sum (fun j n => (h.pass j).probeCost (r n) n)
    (fun j => major_probe hr _))

lemma major_merge : Major (fun n => mergeCost (r n) n) :=
  size.mul ((hr.test.add (size.mul (hr.test.add hr.test))).add hr.coin)

lemma major_ideal : Major (fun n => idealCost h (r n) n) := by
  have ht := (major_ticks h).pow 2
  have hu := (const 4).mul ht
  have hv := hr.value.add hr.value
  have hk := (const 1).add (ht.mul hu)
  have hc := (const h.countY).mul (((hk.add size).mul (major_merge hr)).add hv)
  have ha := (size.mul (major_unit h hr)).add (hu.mul (size.mul hr.test))
  exact (size.mul hr.test).add (((size.add (const 1)).mul hr.value).add
    (ht.mul ((hc.add ha).add hv)))

omit hr in
lemma fixed (w : Rate) : Rates (fun _ => w) :=
  ⟨const _,const _,const _⟩

omit hr in
lemma major_depth : Major (depth h) := by
  have hm := (major_ideal h (fixed coinRate)).ceil (1/η)
  apply (hm.add (const 1)).le
  intro n
  simp only [depth,one_div,inv_mul_eq_div]
  exact Nat.add_le_add_right (Nat.log_le_self _ _) _

omit hr in
theorem major_random (w : Rate) :
    Major (fun n => idealCost h (w.charge (depth h n)) n) :=
  major_ideal h (r := fun n => w.charge (depth h n))
    ⟨const _,const _,(major_depth h).mul (const w.coin)⟩

end Tight.Exec
#print axioms Tight.Exec.major_random
