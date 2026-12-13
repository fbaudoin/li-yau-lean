import LiYau.TransportRectangle

/-! # Local L¹ control for a bracket-generating family in Euclidean coordinates -/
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

theorem select {S T : Set E} (k : IsCompact S) (l : IsCompact T) (m : ν S ≠ 0)
    {f : E → ℝ} (c : Continuous f) :
    ∃ a : ℝ, (∫ y in T, |f y - a| ∂ν) ≤
      (ν.real S)⁻¹ * ∫ z in S ×ˢ T, |f z.1 - f z.2| ∂λ₁ := by
  have i := ((c.comp continuous_fst).sub (c.comp continuous_snd)).abs.continuousOn.integrableOn_compact
    (k.prod l) (μ := λ₁)
  have j := i
  rw [IntegrableOn,← Measure.prod_restrict] at j
  obtain ⟨x,_,b⟩ := exists_le_setAverage m k.measure_lt_top.ne j.integral_prod_left
  refine ⟨f x,?_⟩
  erw [setIntegral_prod _ i]
  rw [setAverage_eq] at b
  simpa only [smul_eq_mul,Function.comp_apply,Pi.sub_apply,abs_sub_comm (f x)] using b

variable {ν}

theorem Motion.oscillation (m : Motion ν V U x u M)
    (b : (fderiv ℝ (endpoint M) (u,x)).IsInvertible) :
    ∃ W ∈ 𝓝 x, IsCompact W ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ f : E → ℝ, ContDiff ℝ ∞ f → ∃ a : ℝ,
      (∫ y in W, |f y - a| ∂ν) ≤ C * ∫ z in U, horizontalNorm V f z ∂ν := by
  obtain ⟨S,_,T,_,k,l,D,C,p,q,t,c,i,d,o⟩ := m.rect b
  let R := S ×ˢ T
  have h : ContinuousOn (endpoint M) R :=
    fun z a => (c z a).continuousAt.continuousWithinAt
  have v := (k.prod l).image_of_continuousOn h
  obtain ⟨L,a,W,j,r,s,u⟩ := rectangle (eventually_mem_set.mpr o)
  have g : L ×ˢ W ⊆ endpoint M '' R := fun z b => u _ b.1 _ b.2
  refine ⟨W,j,s,(ν.real L)⁻¹ * (C * (ν.real S * D)),by positivity,fun f e => ?_⟩
  obtain ⟨y,z⟩ := select ν r s (ν.measure_pos_of_mem_nhds a).ne' e.continuous
  let G := fun z : E × E => |f z.1 - f z.2|
  have w : Continuous G := ((e.continuous.comp continuous_fst).sub
    (e.continuous.comp continuous_snd)).abs
  refine ⟨y,z.trans ?_⟩
  simp only [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h₁ := setIntegral_mono_set (w.continuousOn.integrableOn_compact v (μ := ν.prod ν))
    (ae_of_all _ fun _ => abs_nonneg _) (Eventually.of_forall g)
  refine h₁.trans ((upper (ν.prod ν) (k.prod l) c i d w.continuousOn (fun _ => abs_nonneg _)).trans ?_)
  exact mul_le_mul_of_nonneg_left (product_bound ν l k (w.comp_continuousOn h)
    (fun z hz => t z hz f e)) q.le


include ν in
theorem local_estimate (k : IsCompact U) (l : x ∈ interior U) (b : ∀ y ∈ U, BracketRank V y) :
    ∃ W ∈ 𝓝 x, IsCompact W ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ f : E → ℝ, ContDiff ℝ ∞ f → ∃ a : ℝ,
      (∫ y in W, |f y - a| ∂ν) ≤ C * ∫ z in U, horizontalNorm V f z ∂ν := by
  obtain ⟨_,_,m,j⟩ := reachable (ν := ν) k l b
  exact m.oscillation j

end
end LiYau.VectorForm.Transport
