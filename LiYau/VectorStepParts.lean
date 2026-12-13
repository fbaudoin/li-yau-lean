import LiYau.VectorStepSkew

/-! # Integration by parts for symmetries of the compact horizontal form -/
open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau.VectorForm
noncomputable section
variable {E H X ι α : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  [Fintype ι] [Fintype α] {V : ι → Field I X} {Z : α → Field I X}
  {f g : X → ℝ} {x : X} {A : ι → X → ℝ}
set_option backward.isDefEq.respectTransparency false
local notation "Y" => horizontal
variable [FiniteDimensional ℝ E]
namespace Bochner
variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
  [SecondCountableTopology X] [CompactSpace X] [IsLocallyFiniteMeasure μ]
  (B : ∀ i, Adjoint μ (V i) (A i))
include B

theorem energy_parts (c : CMDiff ∞ f) (d : CMDiff ∞ g) :
    (∫ x, horizontalPair V f g x ∂μ) = -(∫ x, laplace V A f x * g x ∂μ) := by
  obtain ⟨a,p⟩ := smooth_mem μ V c (HasCompactSupport.of_compactSpace _)
  obtain ⟨b,q⟩ := smooth_mem μ V d (HasCompactSupport.of_compactSpace _)
  have j : ⇑((form μ V).j a) =ᵐ[μ] f := p none
  have i : ⇑((form μ V).j b) =ᵐ[μ] g := q none
  rw [← smooth_energy (adjointsOf B) c (HasCompactSupport.of_compactSpace _) d
    (HasCompactSupport.of_compactSpace _) j i,by_parts V A B c (HasCompactSupport.of_compactSpace _) j]
  congr 1
  apply integral_congr_ae
  filter_upwards [i] with x hx
  rw [hx]

variable [MeasurableSpace E] [BorelSpace E] {ν : Measure E} [ν.IsAddHaarMeasure] [Nontrivial E]
  (s : SmoothDensity I μ ν)
include s

theorem Rotates.identity {w : Field I X} (r : Rotates V w) (u : Adjoint μ w 0)
    (a : ∀ i, CMDiff ∞ (A i)) (c : CMDiff ∞ f) (d : CMDiff ∞ g) :
    (∫ x, Y w (laplace V A f) x * g x ∂μ) =
      ∫ x, laplace V A (Y w f) x * g x ∂μ := by
  have b {p q : X → ℝ} (m : CMDiff ∞ p) (n : CMDiff ∞ q) :
      Integrable (horizontalPair V p q) μ :=
    (show CMDiff ∞ (horizontalPair V p q) from
      ContMDiff.sum fun _ _ => (smooth _ m).mul (smooth _ n)).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have h : CMDiff ∞ (horizontalPair V f g) :=
    ContMDiff.sum fun _ _ => (smooth _ c).mul (smooth _ d)
  have l := u.2 _ h (HasCompactSupport.of_compactSpace _)
  simp_rw [r.pair s c d,Pi.zero_apply,zero_mul,integral_zero] at l
  rw [integral_add (b (smooth _ c) d) (b c (smooth _ d)),energy_parts B (smooth _ c) d,
    energy_parts B c (smooth _ d)] at l
  have e := u.product (laplace_smooth V a c) d (HasCompactSupport.of_compactSpace _)
  simp only [Pi.zero_apply,zero_mul,zero_sub,neg_mul,integral_neg] at e
  linarith


omit [Fintype α] in
theorem rotations [μ.IsOpenPosMeasure] (r : ∀ k, Rotates V (Z k)) (u : ∀ k, Adjoint μ (Z k) 0)
    (a : ∀ i, CMDiff ∞ (A i)) : Symmetries V A Z := by
  intro k f c
  have p := (smooth (Z k) (laplace_smooth V a c)).continuous
  have q := (laplace_smooth V a (smooth (Z k) c)).continuous
  refine Measure.eq_of_ae_eq (μ:=μ) ?_ p q
  have h : ∀ᵐ x ∂μ, (Y (Z k) (laplace V A f) - laplace V A (Y (Z k) f)) x = 0 := by
    apply ae_eq_zero_of_integral_contMDiff_smul_eq_zero I (p.sub q).locallyIntegrable
    intro g d l
    simp only [smul_eq_mul,Pi.sub_apply]
    simp_rw [mul_comm (g _),sub_mul]
    erw [integral_sub ((p.mul d.continuous).integrable_of_hasCompactSupport l.mul_left)
      ((q.mul d.continuous).integrable_of_hasCompactSupport l.mul_left),
      (r k).identity B s (u k) a c d,sub_self]
  exact h.mono fun _ hx => sub_eq_zero.mp hx

end Bochner
end
end LiYau.VectorForm
