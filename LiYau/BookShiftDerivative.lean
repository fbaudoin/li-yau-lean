import LiYau.BookTranslations
import LiYau.BookParts

/-! # Strong differentiation of Euclidean translations on the Sobolev graph -/
open Set Filter Topology MeasureTheory Metric Real
open scoped ENNReal NNReal ContDiff
namespace LiYau.Book.Sobolev
noncomputable section
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}

local notation "ν" => (volume : Measure E)
variable {u : Lp ℝ 2 (volume : Measure E)} {G : Lp E 2 (volume : Measure E)}

omit [MeasurableSpace E] [BorelSpace E] in
theorem line_derivative {φ : E → ℝ} (c : ContDiff ℝ ∞ φ) (x v : E) (s : ℝ) :
    HasDerivAt (fun r : ℝ => φ (x+r • v)) (inner ℝ (gradient φ (x+s • v)) v) s := by
    have d := c.differentiable (by simp) (x+s • v)
    rw [grad_line d,d.lineDeriv_eq_fderiv]
    have p : HasDerivAt (fun r : ℝ => x+r • v) v s := by
      simpa using (((hasDerivAt_id' s).smul_const v).const_add x)
    exact d.hasFDerivAt.comp_hasDerivAt s p

theorem shift_test (h : (u,G) ∈ TestPairs E) (v : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => shift (s • v) u) (shift (t • v) (component v G)) t := by
  obtain ⟨φ,c,k,(a : ⇑u =ᵐ[ν] φ),(b : ⇑G =ᵐ[ν] gradient φ)⟩ := h
  obtain ⟨K,l⟩ := c.lipschitzWith_of_hasCompactSupport k (by simp)
  let J := Ioo (t-1) (t+1)
  let S := (fun z : E × ℝ => z.1 - z.2 • v) '' (tsupport φ ×ˢ Icc (t-1) (t+1))
  have C : IsCompact S := (k.isCompact.prod isCompact_Icc).image (continuous_fst.sub (continuous_snd.smul continuous_const))
  have m : MemLp (S.indicator (fun _ => (K:ℝ) * ‖v‖)) 2 volume :=
    memLp_indicator_const _ C.measurableSet.nullMeasurableSet _ (.inr C.measure_lt_top.ne)
  have A (s : ℝ) : ⇑(shift (s • v) u) =ᵐ[ν] fun x => φ (x+s • v) := shift_ae (u := u) (f := φ) (s • v) a
  have B : ⇑(shift (t • v) (component v G)) =ᵐ[ν] fun x => inner ℝ (gradient φ (x+t • v)) v :=
    shift_ae (u := component v G) (f := fun y => inner ℝ (gradient φ y) v) (t • v) (component_ae (u := G) (G := gradient φ) v b)
  refine dominated_deriv (u := fun s : ℝ => shift (s • v) u) (v := shift (t • v) (component v G)) (t := t) (J := J) (f := fun s x => φ (x+s • v))
    (g := fun s x => inner ℝ (gradient φ (x+s • v)) v)
    isOpen_Ioo (convex_Ioo _ _) (show t ∈ Ioo (t-1) (t+1) from ⟨sub_lt_self _ one_pos,lt_add_of_pos_right _ one_pos⟩) m
    (fun s _ => A s) B ?_ ?_
  · exact fun s _ x => line_derivative c x v s
  intro s i x
  by_cases y : x+s • v ∈ tsupport φ
  · have j : x ∈ S := ⟨(x+s • v,s),⟨y,Ioo_subset_Icc_self i⟩,add_sub_cancel_right _ _⟩
    rw [indicator_of_mem j]
    refine (norm_inner_le_norm (gradient φ (x+s • v)) v).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [gradient,LinearIsometryEquiv.norm_map]
    exact norm_fderiv_le_of_lipschitz ℝ l
  simp only [gradient,fderiv_of_notMem_tsupport ℝ y,map_zero,inner_zero_left,norm_zero]
  exact indicator_nonneg (fun _ _ => mul_nonneg K.coe_nonneg (norm_nonneg v)) _


theorem shift_deriv (h : (u,G) ∈ closure (TestPairs E)) (v : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => shift (s • v) u) (shift (t • v) (component v G)) t := by
  obtain ⟨p,m,l⟩ := mem_closure_iff_seq_limit.mp h
  have r := ((component v).continuous.tendsto G).comp l.snd_nhds
  apply hasDerivAt_of_tendstoUniformly (l := atTop)
    (f := fun n (s : ℝ) => shift (s • v) (p n).1)
    (f' := fun n (s : ℝ) => shift (s • v) (component v (p n).2))
    (g' := fun s : ℝ => shift (s • v) (component v G))
  · rw [Metric.tendstoUniformly_iff]
    intro ε e
    filter_upwards [Metric.tendsto_nhds.mp r ε e] with n i s
    rw [(shift (s • v)).isometry.dist_eq,dist_comm]
    exact i
  · exact Eventually.of_forall fun n => shift_test (u := (p n).1) (G := (p n).2) (m n) v
  exact fun s => ((shift (s • v)).continuous.tendsto u).comp l.fst_nhds

theorem shift_bound (h : (u,G) ∈ closure (TestPairs E)) (v : E) :
    ‖shift v u - u‖ ≤ ‖v‖ * ‖G‖ := by
  have p := (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s : ℝ => shift (s • v) u) (f' := fun s : ℝ => shift (s • v) (component v G))
    (fun s _ => (shift_deriv h v s).hasDerivWithinAt)
    (fun s _ => ((shift (s • v)).norm_map _).le.trans (component_norm v G))
    (mem_univ 0) (mem_univ 1)
  simpa using p

end
end LiYau.Book.Sobolev
