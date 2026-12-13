import LiYau.LieEigenTranslate

/-! # The smooth sum-of-squares spectrum equals the form spectrum on compact groups -/
open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau
noncomputable section
variable {E H X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [Group X] [LieGroup I ∞ X]
  {v : GroupLieAlgebra I X} [Fintype ι] {V : ι → GroupLieAlgebra I X}
  {f g : X → ℝ} {x : X}
variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
namespace Horizontal
variable [I.Boundaryless] [IsTopologicalGroup X] [FiniteDimensional ℝ E]
  [LocallyCompactSpace X] [SecondCountableTopology X] [μ.IsHaarMeasure]
variable {J : Set ℝ} {U W K : Set X} {u : ℝ → X → ℝ} {t : ℝ}
open FormData.IsDirichlet FormData.IsDirichlet.Kernel FormData.IsDirichlet.HorizontalForm

variable [CompactSpace X] {p : ℝ → X → X → ℝ} {r : ℝ}
namespace Eigen


def smoothSpectrum (V : ι → GroupLieAlgebra I X) : Set ℝ :=
  {r | 0 < r ∧ ∃ f : X → ℝ, CMDiff ∞ f ∧ f ≠ 0 ∧
    ∀ x, (∑ i, horizontal (V i) (horizontal (V i) f) x) = -r * f x}

variable [μ.IsMulRightInvariant]

theorem smooth_eigen {v : Lp ℝ 2 μ} (c : CMDiff ∞ f) (j : ⇑v =ᵐ[μ] f) :
    (form μ V).HasOperator v (r • v) ↔
      ∀ x, (∑ i, horizontal (V i) (horizontal (V i) f) x) = -r * f x := by
  obtain ⟨a,w,e,k,m⟩ := generator μ V c (HasCompactSupport.of_compactSpace _)
  rw [show (form μ V).j a = v from Lp.ext (e.trans j.symm)] at m
  have b : ⇑(-w) =ᵐ[μ] fun x => -(∑ i, horizontal (V i) (horizontal (V i) f) x) := by
    filter_upwards [Lp.coeFn_neg w,k] with x u h
    rw [u,Pi.neg_apply,h,laplace_eq_sum]
  have z : ⇑(r • v) =ᵐ[μ] fun x => r*f x := by
    filter_upwards [Lp.coeFn_smul r v,j] with x u h
    rw [u,Pi.smul_apply,smul_eq_mul,h]
  constructor
  · intro l
    rw [(dirichlet μ V).operator_unique m l] at b
    have q := Measure.eq_of_ae_eq (b.symm.trans z)
      (Continuous.neg (continuous_finsetSum _ fun i _ =>
        horizontal_continuous (V i) (smooth (V i) c))) (continuous_const.mul c.continuous)
    intro x
    rw [neg_mul]
    exact neg_eq_iff_eq_neg.mp (congrFun q x)
  intro l
  have q : -w = r • v := by
    apply Lp.ext
    filter_upwards [b,z] with x hx hy
    rw [hx,hy,l,neg_mul,neg_neg]
  rwa [← q]

theorem spectrum (K : (dirichlet μ V).Kernel p) :
    (form μ V).positiveSpectrum = smoothSpectrum V := by
  ext r
  constructor
  · rintro ⟨hr,v,n,l⟩
    obtain ⟨f,c,j,e⟩ := K.continuous_eigen _ l
    have u : f ≠ 0 := by
      intro i
      rw [i] at j
      exact n (Lp.ext (j.trans (Lp.coeFn_zero _ _ _).symm))
    obtain ⟨g,b,i⟩ := nonzero (μ:=μ) I c u
    have y := smooth_average (μ:=μ) b c
    refine ⟨hr,average μ g f,y,fun w => i (congrFun w 1),?_⟩
    obtain ⟨a,k⟩ := (identify μ V).mem _ y (HasCompactSupport.of_compactSpace _)
    apply (smooth_eigen y k).mp
    rw [heat_eigen_iff (dirichlet μ V)]
    intro t ht
    apply Lp.ext
    filter_upwards [K.heat_version ht ((form μ V).j a),k,Lp.coeFn_smul (exp (-r*t))
      ((form μ V).j a)] with x w q z
    rw [w,← K.pair_eq ht x k,z,Pi.smul_apply,smul_eq_mul,q]
    exact commute ((identify μ V).leftKernel K) K.spatial e b.continuous c t ht x
  rintro ⟨hr,f,c,n,l⟩
  obtain ⟨a,j⟩ := (identify μ V).mem _ c (HasCompactSupport.of_compactSpace _)
  refine ⟨hr,_,?_,(smooth_eigen c j).mpr l⟩
  intro e
  rw [e] at j
  exact n (Measure.eq_of_ae_eq (j.symm.trans (Lp.coeFn_zero _ _ _)) c.continuous continuous_zero)

end Eigen
end Horizontal
end
end LiYau
