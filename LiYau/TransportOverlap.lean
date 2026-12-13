import LiYau.MathlibAll

/-! # Comparing local centering constants on intersecting neighborhoods -/
open Set Filter Topology MeasureTheory Metric Real
namespace LiYau.VectorForm.Transport
noncomputable section
variable {X α : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [CompactSpace X] {μ : Measure X} [IsFiniteMeasure μ] {U W : Set X}
  {F : α → X → ℝ} {D : α → ℝ} {a b : α → ℝ}

def Bound (μ : Measure X) (F : α → X → ℝ) (D a : α → ℝ) (U : Set X) :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ i, (∫ y in U, |F i y - a i| ∂μ) ≤ C * D i

def Close (D a b : α → ℝ) :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ i, |a i - b i| ≤ C * D i

variable {d : α → ℝ}

theorem Close.symm (h : Close D a b) : Close D b a := by
  obtain ⟨C,p,t⟩ := h
  exact ⟨C,p,fun i => (abs_sub_comm _ _).trans_le (t i)⟩

theorem Close.trans (h : Close D a b) (j : Close D b d) : Close D a d := by
  obtain ⟨C,p,t⟩ := h
  obtain ⟨B,q,u⟩ := j
  exact ⟨C+B,add_nonneg p q,fun i =>
    (abs_sub_le _ (b i) _).trans ((add_le_add (t i) (u i)).trans_eq (add_mul _ _ _).symm)⟩

theorem diff_int (c : ∀ i, Continuous (F i)) (i : α) (a : ℝ) :
    IntegrableOn (fun y => |F i y - a|) U μ :=
  ((c i).sub continuous_const).abs.integrable_of_hasCompactSupport
    (μ := μ.restrict U) (HasCompactSupport.of_compactSpace _)


variable (c : ∀ i, Continuous (F i))
include c

theorem Bound.mono (h : Bound μ F D a U) (s : W ⊆ U) : Bound μ F D a W := by
  obtain ⟨C,p,t⟩ := h
  exact ⟨C,p,fun i => (setIntegral_mono_set (diff_int c i (a i))
    (ae_of_all _ fun _ => abs_nonneg _) (Eventually.of_forall s)).trans (t i)⟩

theorem Bound.union (h : Bound μ F D a U) (j : Bound μ F D a W) :
    Bound μ F D a (U ∪ W) := by
  obtain ⟨C,p,t⟩ := h
  obtain ⟨B,q,u⟩ := j
  refine ⟨C+B,add_nonneg p q,fun i => ?_⟩
  have m := diff_int (U := U) (μ := μ) c i (a i)
  have n := diff_int (U := W) (μ := μ) c i (a i)
  rw [add_mul]
  refine le_trans (integral_mono_measure (Measure.restrict_union_le _ _)
    (ae_of_all _ fun _ => abs_nonneg _) (Integrable.add_measure m n)) ?_
  rw [integral_add_measure m n]
  exact add_le_add (t i) (u i)

theorem Bound.overlap (h : Bound μ F D a U) (j : Bound μ F D b W)
    (l : μ (U ∩ W) ≠ 0) : Close D a b := by
  let S := U ∩ W
  have e : 0 < μ.real S := ENNReal.toReal_pos l (measure_ne_top _ _)
  obtain ⟨C,p,t⟩ := h.mono c (show S ⊆ U from inter_subset_left)
  obtain ⟨B,q,u⟩ := j.mono c (show S ⊆ W from inter_subset_right)
  refine ⟨(C+B)/μ.real S,by positivity,fun i => ?_⟩
  rw [div_mul_eq_mul_div,le_div_iff₀ e,mul_comm,add_mul]
  have m := diff_int (U := S) (μ := μ) c i (a i)
  have n := diff_int (U := S) (μ := μ) c i (b i)
  refine le_trans ?_ (add_le_add (t i) (u i))
  rw [← integral_add m n,← smul_eq_mul,← setIntegral_const]
  apply integral_mono (integrable_const _) (Integrable.add m n)
  intro x
  dsimp
  rw [abs_sub_comm (F i x) (a i)]
  exact abs_sub_le _ _ _

theorem Bound.replace (h : Bound μ F D a U) (j : Close D a b) :
    Bound μ F D b U := by
  obtain ⟨C,p,t⟩ := h
  obtain ⟨B,q,u⟩ := j
  refine ⟨C+μ.real U*B,by positivity,fun i => ?_⟩
  rw [add_mul,mul_assoc]
  refine le_trans ?_ (add_le_add (t i) (mul_le_mul_of_nonneg_left (u i) measureReal_nonneg))
  have m := diff_int (U := U) (μ := μ) c i (a i)
  rw [← smul_eq_mul,← setIntegral_const,← integral_add m (integrable_const _)]
  exact integral_mono (diff_int c i _) (Integrable.add m (integrable_const _))
    (fun x => abs_sub_le _ _ _)


theorem glue_bounds [PreconnectedSpace X] [Nonempty X] [μ.IsOpenPosMeasure]
    (h : ∀ x : X, ∃ U ∈ 𝓝 x, ∃ a : α → ℝ, Bound μ F D a U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∃ a : ℝ, (∫ y, |F i y - a| ∂μ) ≤ C * D i := by
  choose B n a k using h
  let z := Classical.arbitrary X
  have t (x : X) : Close D (a x) (a z) := by
    refine isPreconnected_univ.induction₂ (fun x y => Close D (a x) (a y))
      ?_ (fun _ _ _ _ _ _ => Close.trans) (fun _ _ _ _ => Close.symm)
      (mem_univ x) (mem_univ z)
    intro w _
    rw [nhdsWithin_univ]
    filter_upwards [eventually_eventually_nhds.mpr (eventually_mem_set.mpr (n w))] with y j
    exact (k w).overlap c (k y)
      (μ.measure_pos_of_mem_nhds (inter_mem (eventually_mem_set.mp j) (n y))).ne'
  have r : Bound μ F D (a z) univ := by
    refine isCompact_univ.induction_on (p := Bound μ F D (a z)) ?_ ?_ ?_ ?_
    · exact ⟨0,le_rfl,fun _ => by simp⟩
    · exact fun _ _ i h => h.mono c i
    · exact fun _ _ h j => h.union c j
    intro x _
    exact ⟨B x,mem_nhdsWithin_of_mem_nhds (n x),(k x).replace c (t x)⟩
  obtain ⟨C,p,t⟩ := r
  exact ⟨C,p,fun i => ⟨a z i,by simpa using t i⟩⟩

end
end LiYau.VectorForm.Transport
