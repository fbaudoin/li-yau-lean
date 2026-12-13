import LiYau.TransportEndpoint

/-! # Comparing oscillations on product neighborhoods with displacements -/
open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau.VectorForm.Transport
noncomputable section
variable {E P ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P] {x : E} {s : P} {F : P × E → E}
  {U W : Set E}
local notation "J" => 𝓘(ℝ,E)
variable [MeasurableSpace E] [BorelSpace E] (ν : Measure E) [ν.IsAddHaarMeasure]
variable [Fintype ι] {V : ι → Field 𝓘(ℝ,E) E} {u : E}
  {M : E × E → E} {G : ℝ × E → E}
local notation "τ" => (volume : Measure ℝ)

local notation "λ₁" => Measure.prod ν ν

theorem product_bound {S : Set E} (k : IsCompact W) (l : IsCompact S)
    {f : E × E → ℝ} (c : ContinuousOn f (S ×ˢ W))
    {D : ℝ} (a : ∀ t ∈ S, (∫ y in W, f (t,y) ∂ν) ≤ D) :
    (∫ z in S ×ˢ W, f z ∂λ₁) ≤ ν.real S * D := by
  have i := c.integrableOn_compact (l.prod k) (μ := λ₁)
  rw [setIntegral_prod _ i]
  rw [IntegrableOn,← Measure.prod_restrict] at i
  have h : IsFiniteMeasure (ν.restrict S) := isFiniteMeasure_restrict.mpr l.measure_lt_top.ne
  exact le_trans (setIntegral_mono_on i.integral_prod_left (integrable_const _)
    l.measurableSet a) (by rw [setIntegral_const,smul_eq_mul])

variable {ν}

theorem Motion.rect (m : Motion ν V U x u M)
    (b : (fderiv ℝ (endpoint M) (u,x)).IsInvertible) :
    ∃ S ∈ 𝓝 u, ∃ T ∈ 𝓝 x, IsCompact S ∧ IsCompact T ∧
      ∃ D C : ℝ, 0 ≤ D ∧ 0 < C ∧
      (∀ a ∈ S, Moves ν V U T D (fun y => M (a,y))) ∧
      (∀ z ∈ S ×ˢ T, ContDiffAt ℝ ∞ (endpoint M) z) ∧
      InjOn (endpoint M) (S ×ˢ T) ∧
      (∀ z ∈ S ×ˢ T, |(fderiv ℝ (endpoint M) z).det| ≤ C) ∧
      endpoint M '' (S ×ˢ T) ∈ 𝓝 (endpoint M (u,x)) := by
  obtain ⟨c,_,_,W,h,k,D,p,t⟩ := m
  have e : ∀ᶠ z in 𝓝 (u,x), ContDiffAt ℝ ∞ (endpoint M) z :=
    c.mono fun _ a => a.prodMk contDiffAt_snd
  obtain ⟨O,l,i,r⟩ := chart e.self_of_nhds b
  let C := |(fderiv ℝ (endpoint M) (u,x)).det| + 1
  have d : ∀ᶠ z in 𝓝 (u,x), |(fderiv ℝ (endpoint M) z).det| < C :=
    ((ContinuousLinearMap.continuous_det.continuousAt.comp
      (e.self_of_nhds.continuousAt_fderiv (by simp))).abs).eventually
        (gt_mem_nhds (lt_add_one _))
  obtain ⟨S,j,T,a,q,w,f⟩ := rectangle (((e.and d).and (eventually_mem_set.mpr l)).and
    ((continuousAt_fst.eventually t).and (continuousAt_snd.eventually (eventually_mem_set.mpr h))))
  refine ⟨S,j,T,a,q,w,D,C,p,by unfold C; positivity,?_,fun _ y => (f _ y.1 _ y.2).1.1.1,
    i.mono (fun _ y => (f _ y.1 _ y.2).1.2),fun _ y => (f _ y.1 _ y.2).1.1.2.le,?_⟩
  · intro y hy
    have v := (f y hy x (mem_of_mem_nhds a)).2.1
    exact smaller v.2 k (fun z hz => (f y hy z hz).2.2) v.1
  rw [← r,Filter.mem_map,nhds_prod_eq]
  exact mem_of_superset (prod_mem_prod j a) (subset_preimage_image _ _)

end
end LiYau.VectorForm.Transport
