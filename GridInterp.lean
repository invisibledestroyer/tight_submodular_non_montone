import GridSlices

/-! 闭网格单元上的张量积线性插值。坐标 t 用原文单位。 -/
noncomputable section
namespace Tight.FiniteLP.Mesh
open Function
variable {g : Mesh}

abbrev Space (g : Mesh) := g.Axis → ℝ

def Inside (t : g.Space) : Prop := ∀ i, 0 ≤ t i ∧ g.m * t i ≤ g.cap i

def frac (a : g.Node) (t : g.Space) (i : g.Axis) : ℝ := g.m * t i - (a i).val
def Cell (a : g.Node) (t : g.Space) : Prop :=
  ∀ i, g.edge a i ∧ 0 ≤ frac a t i ∧ frac a t i ≤ 1

lemma mpos (g : Mesh) : (0:ℝ) < g.m := Nat.cast_pos.mpr (by have := g.hm; omega)

lemma cap_pos (i : g.Axis) : 0 < g.cap i := by
  have h := g.hm
  have l := g.hL
  cases i with
  | none => exact Nat.mul_pos (by omega) (by omega)
  | some => exact show 0 < g.m by omega

def baseNode (t : g.Space) : g.Node := fun i =>
  ⟨min ⌊(g.m : ℝ) * t i⌋₊ (g.cap i - 1), Nat.lt_succ_of_le
    ((min_le_right _ _).trans (Nat.sub_le _ _))⟩

lemma Inside.cell {t : g.Space} (ht : Inside t) : Cell (baseNode t) t := by
  intro i
  have hi := cap_pos i
  have hu := (ht i).2
  have hp := mul_nonneg g.mpos.le (ht i).1
  have h0 := Nat.floor_le hp
  have h1 := Nat.lt_floor_add_one ((g.m : ℝ) * t i)
  unfold edge frac baseNode
  dsimp only
  rcases le_total ⌊(g.m : ℝ) * t i⌋₊ (g.cap i - 1) with hh | hh
  · rw [min_eq_left hh]
    exact ⟨by omega, by linarith, by linarith⟩
  rw [min_eq_right hh]
  have hh' : ((g.cap i - 1 : ℕ) : ℝ) ≤ ⌊(g.m : ℝ) * t i⌋₊ := by exact_mod_cast hh
  rw [Nat.cast_sub hi, Nat.cast_one] at hh' ⊢
  exact ⟨by omega, by linarith, by linarith⟩

def mix (r u v : ℝ) := (1-r)*u + r*v

lemma mix_mono {r u v a b : ℝ} (h : 0 ≤ r) (h' : r ≤ 1) (hu : u ≤ a) (hv : v ≤ b) :
    mix r u v ≤ mix r a b :=
  add_le_add (mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr h')) (mul_le_mul_of_nonneg_left hv h)

@[simp] lemma mix_same (r u : ℝ) : mix r u u = u := by unfold mix; ring
@[simp] lemma mix_zero (u v : ℝ) : mix 0 u v = u := by simp [mix]
@[simp] lemma mix_one (u v : ℝ) : mix 1 u v = v := by simp [mix]

def sweep (a : g.Node) (t : g.Space) (F : g.Node → ℝ) : List g.Axis → g.Node → ℝ
  | [], x => F x
  | i :: l, x => mix (frac a t i) (sweep a t F l (update x i (a i)))
    (sweep a t F l (update x i (g.step a i i)))

def axes (g : Mesh) := Encodable.sortedUniv g.Axis

def interp (F : g.Node → ℝ) (t : g.Space) : ℝ :=
  sweep (baseNode t) t F g.axes g.origin.val

variable {a b : g.Node} {t u : g.Space} {F G : g.Node → ℝ} {l l' : List g.Axis}

lemma sweep_perm (a : g.Node) (t : g.Space) (F : g.Node → ℝ) (hp : l.Perm l') (x : g.Node) :
    sweep a t F l x = sweep a t F l' x := by
  induction hp generalizing x with
  | nil => rfl
  | cons i _ ih => simp only [sweep,ih]
  | swap i j l =>
    by_cases h : j = i
    · rw [h]
    simp only [sweep, update_comm h, mix]
    ring
  | trans _ _ ih₁ ih₂ => exact (ih₁ x).trans (ih₂ x)

lemma sweep_face (ha : Cell a t) (hb : Cell b t) (F : g.Node → ℝ) (l : List g.Axis)
    (x : g.Node) : sweep a t F l x = sweep b t F l x := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih =>
    simp only [sweep,ih]
    obtain ⟨ea,ha₁,ha₂⟩ := ha i
    obtain ⟨eb,hb₁,hb₂⟩ := hb i
    unfold frac at *
    rcases lt_trichotomy (a i) (b i) with h | h | h
    · have h' : ((a i).val : ℝ) + 1 ≤ (b i).val := by exact_mod_cast Nat.succ_le_of_lt h
      have he : g.step a i i = b i := by
        apply Fin.ext
        rw [step_at ea]
        exact_mod_cast (show ((a i).val : ℝ) + 1 = (b i).val by linarith)
      rw [show g.m * t i - (a i).val = (1:ℝ) by linarith,
        show g.m * t i - (b i).val = (0:ℝ) by linarith, mix_one,mix_zero,he]
    · have he : g.step a i i = g.step b i i := Fin.ext (by rw [step_at ea,step_at eb,h])
      rw [h,he]
    · have h' : ((b i).val : ℝ) + 1 ≤ (a i).val := by exact_mod_cast Nat.succ_le_of_lt h
      have he : g.step b i i = a i := by
        apply Fin.ext
        rw [step_at eb]
        exact_mod_cast (show ((b i).val : ℝ) + 1 = (a i).val by linarith)
      rw [show g.m * t i - (a i).val = (0:ℝ) by linarith,
        show g.m * t i - (b i).val = (1:ℝ) by linarith, mix_zero,mix_one,he]

lemma Cell.inside (h : Cell a t) : Inside t := by
  intro i
  obtain ⟨he,h1,h2⟩ := h i
  unfold frac at h1 h2
  have hu : ((a i).val : ℝ) + 1 ≤ g.cap i := by exact_mod_cast Nat.succ_le_of_lt he
  exact ⟨nonneg_of_mul_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) (a i).val]) g.mpos,
    by linarith⟩

lemma Cell.interp_eq (h : Cell a t) (F : g.Node → ℝ) :
    interp F t = sweep a t F g.axes g.origin.val := sweep_face h.inside.cell h _ _ _

lemma sweep_linear (a : g.Node) (t : g.Space) (l : List g.Axis) (x : g.Node)
    (r s c : ℝ) (F G : g.Node → ℝ) :
    sweep a t (fun v => r * F v + s * G v + c) l x =
      r * sweep a t F l x + s * sweep a t G l x + c := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih => simp only [sweep,ih,mix]; ring

lemma interp_sub (F G : g.Node → ℝ) (t : g.Space) :
    interp (fun v => F v - G v) t = interp F t - interp G t := by
  simpa [interp,sub_eq_add_neg] using
    sweep_linear (baseNode t) t g.axes g.origin.val 1 (-1) 0 F G

/-- 所有有权重的顶点均在各坐标的两端点中。 -/
def Vertex (a x : g.Node) : Prop := ∀ j, x j = a j ∨ x j = g.step a j j

lemma sweep_le (h : Cell a t) {x : g.Node}
    (hx : ∀ j, j ∉ l → x j = a j ∨ x j = g.step a j j)
    (he : ∀ v, Vertex a v → (∀ j, j ∉ l → v j = x j) → F v ≤ G v) :
    sweep a t F l x ≤ sweep a t G l x := by
  induction l generalizing x with
  | nil => exact he x (fun j => hx j (by simp)) (fun _ _ => rfl)
  | cons i l ih =>
    rw [sweep,sweep]
    apply mix_mono (h i).2.1 (h i).2.2
    · apply ih
      · intro j hj
        by_cases e : j = i
        · subst j; simp
        rw [update_of_ne e]
        exact hx _ (by simp [hj,e])
      intro v hv heq
      apply he v hv
      intro j hj
      simp only [List.mem_cons,not_or] at hj
      rw [heq j hj.2,update_of_ne hj.1]
    · apply ih
      · intro j hj
        by_cases e : j = i
        · subst j; simp
        rw [update_of_ne e]
        exact hx _ (by simp [hj,e])
      intro v hv heq
      apply he v hv
      intro j hj
      simp only [List.mem_cons,not_or] at hj
      rw [heq j hj.2,update_of_ne hj.1]

lemma interp_le (h : Cell a t) (he : ∀ v, Vertex a v → F v ≤ G v) : interp F t ≤ interp G t := by
  rw [h.interp_eq F,h.interp_eq G]
  exact sweep_le h (by simp [axes]) fun v hv _ => he v hv

@[simp] lemma sweep_const (a : g.Node) (t : g.Space) (l : List g.Axis) (x : g.Node) (c : ℝ) :
    sweep a t (fun _ => c) l x = c := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih => simp only [sweep,ih,mix_same]

@[simp] lemma interp_const (t : g.Space) (c : ℝ) : interp (fun _ => c) t = c :=
  sweep_const _ _ _ _ _

lemma interp_nonneg (h : Inside t) (hf : ∀ v, 0 ≤ F v) : 0 ≤ interp F t := by
  simpa using interp_le (F := fun _ => 0) h.cell (fun v _ => hf v)

def loc (v : g.Node) : g.Space := fun j => (v j).val / (g.m : ℝ)

lemma loc_scale (v : g.Node) (i : g.Axis) : g.m * loc v i = ((v i).val : ℝ) :=
  mul_div_cancel₀ _ g.mpos.ne'

lemma loc_inside (v : g.Node) : Inside (loc v) := by
  intro i
  rw [loc_scale]
  exact ⟨div_nonneg (Nat.cast_nonneg _) g.mpos.le, Nat.cast_le.mpr (Nat.le_of_lt_succ (v i).isLt)⟩

lemma sweep_node {v : g.Node} (h : Cell a (loc v)) (F : g.Node → ℝ) (x : g.Node)
    (hx : ∀ j, j ∉ l → x j = v j) : sweep a (loc v) F l x = F v := by
  induction l generalizing x with
  | nil => exact congrArg F (funext fun j => hx j (by simp))
  | cons i l ih =>
    have hh : sweep a (loc v) F l (update x i (v i)) = F v := by
      apply ih
      intro j hj
      by_cases e : j = i
      · subst j; simp
      rw [update_of_ne e]
      exact hx _ (by simp [hj,e])
    obtain ⟨he,hl,hu⟩ := h i
    unfold frac at hl hu
    rw [loc_scale] at hl hu
    have h1 : (a i).val ≤ (v i).val := by exact_mod_cast sub_nonneg.mp hl
    have h2 : (v i).val ≤ (a i).val + 1 := by
      exact_mod_cast (show ((v i).val : ℝ) ≤ (a i).val + 1 by linarith)
    rw [sweep,frac,loc_scale]
    rcases Nat.eq_or_lt_of_le h1 with h0 | h0
    · rw [Fin.ext h0,sub_self,mix_zero]
      exact hh
    have heq : g.step a i i = v i := Fin.ext (by rw [step_at he]; omega)
    have heq' : ((v i).val : ℝ) = (a i).val + 1 := by
      exact_mod_cast (show (v i).val = (a i).val + 1 by omega)
    rw [heq',add_sub_cancel_left,mix_one,heq]
    exact hh

@[simp] lemma interp_node (v : g.Node) (F : g.Node → ℝ) : interp F (loc v) = F v :=
  sweep_node (loc_inside v).cell _ _ (by simp [axes])

end Tight.FiniteLP.Mesh

#print axioms Tight.FiniteLP.Mesh.sweep_face
#print axioms Tight.FiniteLP.Mesh.sweep_perm
#print axioms Tight.FiniteLP.Mesh.interp_le
