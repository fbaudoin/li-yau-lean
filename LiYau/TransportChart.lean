import LiYau.VectorBracketKernel

/-! # A local change of variables with upper and lower Jacobian control -/
open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau.VectorForm.Transport
noncomputable section
variable {E P ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P] {x : E} {s : P} {F : P × E → E}
  {U W : Set E}
local notation "J" => 𝓘(ℝ,E)

theorem chart {g : E → E} (c : ContDiffAt ℝ ∞ g x)
    (b : (fderiv ℝ g x).IsInvertible) :
    ∃ U ∈ 𝓝 x, InjOn g U ∧ map g (𝓝 x) = 𝓝 (g x) := by
  obtain ⟨L,h⟩ := b
  have t := c.hasStrictFDerivAt (c.differentiableAt (by simp)).hasFDerivAt (by simp)
  rw [← h] at t
  let e := t.toOpenPartialHomeomorph g
  exact ⟨e.source,e.open_source.mem_nhds (t.mem_toOpenPartialHomeomorph_source),
    e.injOn,t.map_nhds_eq_of_equiv⟩

def part (F : P × E → E) (z : P × E) : E →L[ℝ] E :=
  (fderiv ℝ F z).comp (ContinuousLinearMap.inr ℝ P E)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ P] in
theorem part_spec {z : P × E} (c : ContDiffAt ℝ ∞ F z) :
    HasFDerivAt (fun y => F (z.1,y)) (part F z) z.2 :=
  (c.differentiableAt (by simp)).hasFDerivAt.comp z.2
    ((hasFDerivAt_const (𝕜 := ℝ) z.1 z.2).prodMk (hasFDerivAt_id (𝕜 := ℝ) z.2))

theorem invert {g : E →L[ℝ] E} (i : Function.Injective g) : g.IsInvertible := by
  let l := LinearEquiv.ofBijective g.toLinearMap
    ⟨i,LinearMap.injective_iff_surjective.mp i⟩
  exact ⟨l.toContinuousLinearEquiv,rfl⟩


theorem nonsingular {g : E →L[ℝ] E} :
    g.IsInvertible ↔ 0 < |g.det| := by
  rw [abs_pos]
  change _ ↔ g.toLinearMap.det ≠ 0
  rw [Ne,LinearMap.det_eq_zero_iff_ker_ne_bot,not_not,LinearMap.ker_eq_bot]
  constructor
  · rintro ⟨e,h⟩
    rw [← h]
    exact e.injective
  exact invert

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ P] in
theorem part_cont {z : P × E} (c : ContDiffAt ℝ ∞ F z) :
    ContinuousAt (fun z => |(part F z).det|) z := by
  have h : ContinuousAt (part F) z :=
    (c.continuousAt_fderiv (by simp)).clm_comp continuousAt_const
  exact (ContinuousLinearMap.continuous_det.continuousAt.comp h).abs

theorem fiber_inj {z : P × E} (c : ContDiffAt ℝ ∞ F z) (b : (part F z).IsInvertible) :
    ∃ U ∈ 𝓝 z, InjOn (fun a => (a.1,F a)) U := by
  obtain ⟨L,h⟩ := b
  have d := (hasFDerivAt_fst (𝕜 := ℝ)).prodMk (c.differentiableAt (by simp)).hasFDerivAt
  have j : (fderiv ℝ (fun a => (a.1,F a)) z).IsInvertible := by
    rw [d.fderiv]
    apply invert
    rintro ⟨p,x⟩ ⟨q,y⟩ l
    have e : p = q := congrArg Prod.fst l
    subst q
    have v : fderiv ℝ F z (p,x) = fderiv ℝ F z (p,y) := congrArg Prod.snd l
    have m : (0,x-y) = ((p,x) - (p,y) : P × E) := by simp
    have r : L (x-y) = 0 := by
      change (L : E →L[ℝ] E) _ = _
      rw [h]
      change fderiv ℝ F z (0,x-y) = _
      rw [m,map_sub,v,sub_self]
    rw [sub_eq_zero.mp (L.map_eq_zero_iff.mp r)]
  obtain ⟨U,u,i,_⟩ := chart (contDiffAt_fst.prodMk c) j
  exact ⟨U,u,i⟩

end
end LiYau.VectorForm.Transport
