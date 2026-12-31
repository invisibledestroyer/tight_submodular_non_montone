import PassBands

namespace Tight.FiniteLP

def Densities.index {η : ℚ} {c : Cutoff} {P : Densities} {he : 0 < η}
    (h : P = c.cover he) (x : ℚ) : Fin P.d :=
  h.symm ▸ c.classify he (min x 1) (min_le_right _ _)

lemma Densities.index_bounds {η : ℚ} {c : Cutoff} {P : Densities} {he : 0 < η}
    (h : P = c.cover he) {x : ℚ} (hl : (c:ℚ) ≤ x) (hu : x ≤ 1) :
    P.p (index h x) ≤ x ∧ x ≤ (1+η) * P.p (index h x) := by
  subst P
  simpa only [index,min_eq_left hu] using
    c.classify_spec he (min x 1) (le_min hl c.property.2.le) (min_le_right _ _)

structure Stage where
  η : ℚ
  c : Cutoff
  g : Mesh
  valid : legal η c g

namespace Stage
variable (s : Stage)

lemma pos : 0 < s.η := s.valid.elim fun h _ => h
lemma small : s.η < 1/4 := s.valid.elim fun _ h => h.1
lemma levels : s.g.dens = s.c.cover s.pos := s.valid.elim fun _ h => h.2

def M := s.g.colors s.pos s.c
def threshold := 1/(s.M:ℚ)
def idx (v : ℚ) : Fin s.g.d := Densities.index s.levels v

lemma spec : s.g.admissibleM s.η s.c s.M := s.g.colors_spec s.pos s.c
lemma M_pos : 0 < s.M := s.spec.1
lemma threshold_lt : s.threshold < s.c.val := s.g.next_lt s.pos s.c

lemma bounds {v : ℚ} (hl : s.c.val ≤ v) (hu : v ≤ 1) :
    s.g.p (s.idx v) ≤ v ∧ v ≤ (1+s.η) * s.g.p (s.idx v) :=
  Densities.index_bounds s.levels hl hu

def sparse (v : ℚ) : Prop := v ≤ s.threshold
def skip (v : ℚ) : Prop := s.threshold < v ∧ v < s.c.val
def dense (v : ℚ) : Prop := s.c.val ≤ v

instance (v : ℚ) : Decidable (s.sparse v) := by unfold sparse; infer_instance
instance (v : ℚ) : Decidable (s.skip v) := by unfold skip; infer_instance
instance (v : ℚ) : Decidable (s.dense v) := by unfold dense; infer_instance

lemma cases (v : ℚ) : s.sparse v ∨ s.skip v ∨ s.dense v := by
  rcases le_or_gt v s.threshold with h|h
  · exact .inl h
  rcases lt_or_ge v s.c.val with h'|h'
  · exact .inr (.inl ⟨h,h'⟩)
  exact .inr (.inr h')

lemma exclusive {v : ℚ} (hs : s.sparse v) : ¬s.dense v :=
  (lt_of_le_of_lt hs s.threshold_lt).not_ge

def keep (v : ℚ) := s.g.p (s.idx v) / v

lemma keep_bounds {v : ℚ} (hl : s.dense v) (hu : v ≤ 1) :
    1-s.η ≤ s.keep v ∧ s.keep v ≤ 1 := by
  have hv := s.c.property.1.trans_le hl
  obtain ⟨hp,hx⟩ := s.bounds hl hu
  refine ⟨(le_div_iff₀ hv).mpr ?_,(div_le_one hv).mpr hp⟩
  have hn : 0 ≤ 1-s.η := by linarith only [s.small]
  have hsq := mul_nonneg (sq_nonneg s.η) (s.g.hp (s.idx v)).1.le
  linarith only [mul_le_mul_of_nonneg_left hx hn,hsq]

def atIndex {η : ℚ} {gs : List Mesh} {c : Cutoff} {t : ℝ}
    (h : Grid.Good scheme η t c gs) (j : Fin gs.length) : Stage :=
  ⟨η,atCut η c gs j.val,gs.get j,(good_at h j).1⟩

lemma atIndex_threshold {η : ℚ} {gs : List Mesh} {c : Cutoff} {t : ℝ}
    (h : Grid.Good scheme η t c gs) (j : Fin gs.length) :
    (atIndex h j).threshold = (atCut η c gs (j.val+1):ℚ) := by
  have he : 0 < η := (atIndex h j).pos
  rw [cut_step,advance,dif_pos he]
  rfl

lemma skipped_iff {η : ℚ} {gs : List Mesh} {c : Cutoff} {t : ℝ}
    (h : Grid.Good scheme η t c gs) (j : Fin gs.length)
    {I : Type} [Fintype I] (x : I → ℚ) (i : I) :
    (atIndex h j).skip (x i) ↔ i ∈ omitted η c gs x j := by
  rw [skip,atIndex_threshold,omitted,Finset.mem_filter,and_iff_right (Finset.mem_univ _)]
  rfl

end Stage
end Tight.FiniteLP
#print axioms Tight.FiniteLP.Stage.keep_bounds
#print axioms Tight.FiniteLP.Stage.skipped_iff
