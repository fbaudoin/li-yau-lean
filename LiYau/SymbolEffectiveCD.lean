import LiYau.SymbolLineAnalytic
import LiYau.SymbolUncoupled

/-! # Eliminating the proportionality constant for ordinary CD -/
open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau
noncomputable section
open VectorForm
variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
set_option backward.isDefEq.respectTransparency false
namespace DiffusionSymbol
variable {f g : X → ℝ} {x : X} (A : DiffusionSymbol I X)
variable [MeasurableSpace X] {μ : Measure X}
variable {A} [BorelSpace X]
  [FiniteDimensional ℝ E] [LocallyCompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace E] [BorelSpace E] {ν : Measure E} [ν.IsAddHaarMeasure]
  (s : SmoothDensity I μ ν)
include s
variable [I.Boundaryless] [CompleteSpace X] {p : ℝ → X → X → ℝ}
  (d : A.SubunitDistance) (q : SmoothKernel I p)
  (K : letI := s.locallyFinite; (A.dirichlet s).Kernel p)
  {b N R : ℝ}
open FormData.IsDirichlet FormData.IsDirichlet.Kernel
include K d q
variable {Z : DiffusionSymbol I X} {ρ κ ρ₁ : ℝ}
  (j : (A.calculus s Z).Commutes) (cd : (A.calculus s Z).CD (-ρ₁) ρ κ N)
  (n : 0 < N) (y : 0 < ρ) (k : 0 ≤ κ)
include cd n y k
omit d q K [CompleteSpace X] in
theorem effective_lower {C : ℝ} (l : 0 ≤ C)
    (z : ∀ x, ∀ f g : X → ℝ, Z.pair f g x = C*A.pair f g x)
    (h : R ≤ ρ₁) (u₀ : R ≤ ρ₁/(1+κ/ρ)) :
    A.BakryEmery s R (N*(1+κ/ρ)) := by
  have weaken (u : A.BakryEmery s ρ₁ N) : A.BakryEmery s R (N*(1+κ/ρ)) := by
    intro f c x
    apply le_trans _ (u f c x)
    exact add_le_add (div_le_div_of_nonneg_left (sq_nonneg _) n
      (le_mul_of_one_le_right n.le (le_add_of_nonneg_right (by positivity))))
      (mul_le_mul_of_nonneg_right h (A.pair_nonneg _ _))
  rcases k.eq_or_lt with rfl|p
  · exact weaken (uncoupled_bakry s cd y)
  rcases l.eq_or_lt with rfl|i
  · apply weaken
    intro f c x
    have H : Continuous (fun r : ℝ => (A.operator s f x)^2/N + (ρ₁-κ*r)*A.pair f f x) := by
      fun_prop
    have U := H.continuousWithinAt (x:=0) (s:=Ioi 0) |>.tendsto
    rw [mul_zero,sub_zero] at U
    apply le_of_tendsto U
    filter_upwards [self_mem_nhdsWithin] with r hr
    simpa [div_eq_mul_inv] using proportional_bakry_family s cd le_rfl
      (inv_pos.mpr (show 0 < r from hr)) z f c x
  let v := κ/(ρ*C)
  have P : 0 < v := by unfold v; positivity
  have U := proportional_bakry_family s cd l P z
  have V : v*C = κ/ρ := by unfold v; field_simp
  have Y : κ/v = ρ*C := by unfold v; field_simp
  rw [V,Y,sub_add_cancel] at U
  intro f c x
  exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right u₀
    (A.pair_nonneg f x))) (U f c x)

omit d q K [CompleteSpace X] in
theorem effective_bakry {C : ℝ} (l : 0 ≤ C)
    (z : ∀ x, ∀ f g : X → ℝ, Z.pair f g x = C*A.pair f g x) (h : 0 ≤ ρ₁) :
    A.BakryEmery s 0 (N*(1+κ/ρ)) := by
  exact effective_lower s cd n y k l z h (div_nonneg h (by positivity))

include j
omit q K [CompleteSpace X] in
theorem line_effective [Nontrivial X] (m : Module.finrank ℝ E = 1) (h : 0 ≤ ρ₁) :
    A.BakryEmery s 0 (N*(1+κ/ρ)) := by
  obtain ⟨C,l,z⟩ := line_constant d s j m
  exact effective_bakry s cd n y k l z h

theorem line_kernel [Nontrivial X] (m : Module.finrank ℝ E = 1) (h : 0 ≤ ρ₁) :
    A.PointwiseLY p (N*(1+κ/ρ)/2) 0 1 :=
  bakry_kernel s d q K (line_effective s d j cd n y k m h) (by positivity) le_rfl
omit q K [CompleteSpace X] in
theorem line_lower [Nontrivial X] (m : Module.finrank ℝ E = 1) :
    A.BakryEmery s (min ρ₁ 0) (N*(1+κ/ρ)) := by
  obtain ⟨C,l,z⟩ := line_constant d s j m
  apply effective_lower s cd n y k l z (min_le_left _ _)
  rw [le_div_iff₀ (by positivity),mul_add,mul_one]
  exact (add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg
    (min_le_right _ _) (by positivity))).trans (min_le_left _ _)

theorem line_signed [Nontrivial X] (m : Module.finrank ℝ E = 1) :
    let M := N*(1+κ/ρ)
    A.PointwiseLY p (BG.A 1 M) (BG.A 1 M * max 0 (-ρ₁)) (BG.delta 1) := by
  have H := bakry_signed s d q K (line_lower s d j cd n y k m) (by positivity)
  have E : max 0 (-(min ρ₁ 0)) = max 0 (-ρ₁) := by
    rcases le_total ρ₁ 0 with l|l
    · rw [min_eq_left l]
    rw [min_eq_right l,neg_zero,max_self,max_eq_left (neg_nonpos.mpr l)]
  rw [E] at H
  exact H

end DiffusionSymbol
end
end LiYau
