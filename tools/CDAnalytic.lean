import LiYau.SymbolLineWeak
import LiYau.SymbolLinePoincare
import LiYau.SymbolDirectional
import LiYau.SymbolDenseScalar
import LiYau.SymbolSplitCorollaries
import LiYau.SymbolProjection
import LiYau.SymbolRadialAnalytic
import LiYau.SymbolProportional

/-! # Generalized curvature-dimension with geometric assumptions at infinity

Run `lake env lean tools/CDAnalytic.lean` after building LiYau.
These examples supply the analytic hypotheses to the two manuscript
corollaries and the full weak-solution estimate.
-/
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

/- No auxiliary comparison in dimension one. In nonnegative curvature
the ordinary inequality has time derivative coefficient one. -/
include j cd n y k in
example [Nontrivial X] (m : Module.finrank ℝ E = 1) (r : 0 ≤ ρ₁) :
    A.PointwiseLY p (N*(1+κ/ρ)/2) 0 1 :=
  line_kernel s d q K j cd n y k m r

include j cd n y k in
example (m : Module.finrank ℝ E = 1) :
    A.GradientBounds Z μ p ∧ (∀ t > 0, ∀ x, (∫ y, p t x y ∂μ) = 1) :=
  line_analytic s d q K j cd n y k m

/- The common-length ratio can have Gaussian growth. -/
include j cd n y k in
example {B : ℝ} (b : 0 ≤ B) (o : X)
    (h : Dense {x : X | ∀ ξ η : TangentSpace I x →L[ℝ] ℝ, Z.map x ξ = A.map x η →
      η (A.map x η) ≤ exp (B*(1+dist x o ^ 2))*ξ (Z.map x ξ)}) :
    let b := dimensionFactor κ ρ
    0 < BG.A b N ∧ 1 ≤ BG.delta b ∧
      A.PointwiseLY p (BG.A b N) (BG.A b N * max 0 (-ρ₁)) (BG.delta b) :=
  gaussian_li_yau s d q K j cd n y k (gaussian_of_common b h)

/- A proper function annihilated by Z, with no bound on its Laplacian.
There is no comparison assumption in the remaining directions. -/
include j cd n y k in
example {C : ℝ} (h : CMDiff ∞ f) (p₀ : ∀ x, 0 < f x)
    (l : ∀ r : ℝ, IsCompact {x | f x ≤ r})
    (b : ∀ x, A.pair f f x ≤ C*f x^2) (z : ∀ x, Z.map x (mvfderiv I f x) = 0) :
    A.GradientBounds Z μ p ∧ (∀ t > 0, ∀ x, (∫ y, p t x y ∂μ) = 1) := by
  apply eigen_analytic s d q K j cd n y k h p₀ l (C:=C)
  intro x
  apply subset_closure
  exact ⟨0,by rw [z,zero_smul],b x,by simpa using (A.pair_nonneg f x).trans (b x)⟩

/- Pointwise proportionality on a dense part of the exterior.
There is no chosen scalar function. -/
include j cd n y k in
example {D : Set X} (m : IsCompact D) (B : DiffusionSymbol I X) (t : A.Transverse B)
    (h : Dᶜ ⊆ closure {x | ∃ r : ℝ, ∀ f : X → ℝ, CMDiff ∞ f →
      Z.pair f f x = B.pair f f x + r*A.pair f f x}) :
    A.HasHeight s :=
  (analytic_iff_height s d q K j cd n y k).mp
    (dense_sum_analytic s d q K j cd n y k B m (fun x _ => t x) h)

/- The comparison on thin annuli suffices for positive weak solutions. -/
include j cd n y k in
example [Nonempty X] {u : ℝ → X → ℝ} {T : ℝ} {o : X} (h : A.GaussianOverlap Z o)
    (jT : 0 < T) (v : letI := s.locallyFinite; (A.form μ).PositiveWeak T u) :
    letI := s.locallyFinite
    letI := s.full
    let b := dimensionFactor κ ρ
    ∃ τ : Measure X, PositiveTrace μ p (Ioo 0 T) u τ ∧
      (∀ η, PositiveTrace μ p (Ioo 0 T) u η → η = τ) ∧
      let U := fun t x => ∫ y, p t x y ∂τ
      (A.dirichlet s).SolutionLY (A.isClosure s).dominant T
        (BG.A b N) (BG.A b N * max 0 (-ρ₁)) (BG.delta b) u U ∧
      ∀ t ∈ Ioo 0 T, ∀ x, A.TwoAt Z U t ((2*ρ/3)*t)
        (BG.coeff b (-ρ₁) t) (BG.errorTerm b N (-ρ₁) t) x :=
  gaussian_weak s d q K j cd n y k h jT v

/- Rank jumps are allowed off the dense set. -/
include j cd n y k in
example (t : Dense {x | Disjoint (LinearMap.range (A.map x).toLinearMap)
    (LinearMap.range (Z.map x).toLinearMap)}) :
    let b := dimensionFactor κ ρ
    0 < BG.A b N ∧ 1 ≤ BG.delta b ∧
      A.PointwiseLY p (BG.A b N) (BG.A b N * max 0 (-ρ₁)) (BG.delta b) :=
  split_li_yau s d q K j cd n y k ((common_of_dense_disjoint t).bounded le_rfl) le_rfl

/- Uniform domination suffices without an ordinary Bakry–Émery estimate. -/
include j cd n y k in
example {C : ℝ} (l : 0 ≤ C)
    (h : ∀ (x : X) (g : X → ℝ), CMDiff ∞ g → Z.pair g g x ≤ C * A.pair g g x) :
    A.HasHeight s :=
  split_height s d q K j cd n y k (overlap_of_domination h) l

/- A bounded horizontal component plus a transverse remainder. The latter
can be unbounded. No curvature condition on the remainder is used. -/
include j cd n y k in
example {C : ℝ} (l : 0 ≤ C) (B : DiffusionSymbol I X) (t : A.Transverse B)
    (a : X → ℝ) (u : ∀ x, a x ≤ C)
    (e : ∀ (x : X) (ξ : TangentSpace I x →L[ℝ] ℝ),
      Z.map x ξ = B.map x ξ + a x • A.map x ξ) :
    A.GradientBounds Z μ p ∧ (∀ t > 0, ∀ x, (∫ y, p t x y ∂μ) = 1) := by
  apply common_analytic s d q K j cd n y k l
  intro x
  apply subset_closure
  intro ξ η h
  have P : B.map x ξ = 0 := by
    apply Submodule.disjoint_def.mp (t x) _ _ ⟨ξ,rfl⟩
    refine ⟨η - a x • ξ,?_⟩
    change A.map x (η - a x • ξ) = B.map x ξ
    rw [map_sub,map_smul,← h,e,add_sub_cancel_right]
  have V : A.map x η = a x • A.map x ξ := by rw [← h,e,P,zero_add]
  calc
    _ = a x * ξ (Z.map x ξ) := by rw [V,map_smul,A.symm,h]; rfl
    _ ≤ _ := mul_le_mul_of_nonneg_right (u x) (Z.nonneg x ξ)

/- The spatial criterion supplies both heat assumptions with arbitrary coupling. -/
include j cd n y k in
example {C : ℝ} (u : 0 ≤ C) (h : CMDiff ∞ f)
    (g : ∀ r : ℝ, IsCompact {x | f x ≤ r})
    (w : ∀ x, 0 ≤ f x ∧ -(C*f x) ≤ A.operator s f x ∧ A.pair f f x ≤ C*(f x)^2) :
    let b := dimensionFactor κ ρ
    0 < BG.A b N ∧ 1 ≤ BG.delta b ∧
      A.PointwiseLY p (BG.A b N) (BG.A b N * max 0 (-ρ₁)) (BG.delta b) := by
  obtain ⟨b,mass⟩ := exhaustion_analytic s d q K j cd n y k u h g w
  exact cd_li_yau s d q K mass j cd n y k b

include n y in
example (H : (A.calculus s Z).CD (-ρ₁) ρ 0 N) :
    A.FourthData μ p ∧ Z.FourthData μ p :=
  uncoupled_both_fourth s d q K n y H

/- A compact modification of the horizontal generator. No comparison of
the auxiliary symbol with the horizontal one is needed. -/
include j cd n y k in
example {B : DiffusionSymbol I X} {p' : ℝ → X → X → ℝ}
    (d' : B.SubunitDistance) (q' : SmoothKernel I p')
    (K' : letI := s.locallyFinite; (B.dirichlet s).Kernel p')
    {r N' : ℝ} (h : B.BakryEmery s r N') (v : 0 < N')
    {D : Set X} (kD : IsCompact D) (e : ∀ x ∉ D, ∀ g : X → ℝ, CMDiff ∞ g →
      A.operator s g x = B.operator s g x) :
    A.FourthData μ p ∧ Z.FourthData μ p := by
  apply (analytic_iff_fourth s d q K j cd n y k).mp
  exact projection_bakry s s (φ:=id) contMDiff_id (fun _ i => i) kD
    (speed:=fun _ => 1) (M:=1) (fun _ _ => ⟨zero_le_one,le_rfl⟩)
    (fun x i g a => by simpa using e x i g a) d q K j cd n y k d' q' K' h v

/- One proper coordinate, allowing a different sign on each end. -/
include j cd n y k in
example (c : CMDiff ∞ f) (h : ∀ r : ℝ, IsCompact {x | (f x)^2+1 ≤ r})
    {D : Set X} (kD : IsCompact D) {C : ℝ} (v : 0 ≤ C)
    (a : ∀ x ∉ D, -(C*((f x)^2+1)) ≤ f x * A.operator s f x)
    (b : ∀ x ∉ D, A.pair f f x ≤ C*((f x)^2+1)) :
    A.GradientBounds Z μ p ∧ (∀ t > 0, ∀ x, (∫ y, p t x y ∂μ) = 1) := by
  apply radial_analytic s (u:=fun _ : Unit => f) (F:={Unit.unit}) (fun _ => c) _
    kD v _ _ d q K j cd n y k
  all_goals simp only [radiusSq,Finset.sum_singleton]; assumption

variable {D : Set X} (compact : IsCompact D) {C : ℝ} (pC : 0 ≤ C)
  (z : ∀ x ∉ D, ∀ f g : X → ℝ, Z.pair f g x = C * A.pair f g x)
include compact pC z j cd n y k

example {o : X} {r : ℝ} (hr : 0 < r)
    (c : ∀ x ∈ closure (ball o r), ∀ᶠ y in 𝓝 x, CMDiffAt ∞ f y) :
    let b := dimensionFactor κ ρ
    let C := ballConstant (BG.A b N) (BG.delta b) (thetaA (BG.A b N))
    (∫ x in ball o r, |f x - ⨍ y in ball o r, f y ∂μ| ∂μ) ≤
      C * r * exp (C * (√(BG.A b N * max 0 (-ρ₁)) * r)) *
        ∫ x in ball o r, √(A.pair f f x) ∂μ :=
  by
    obtain ⟨w,mass⟩ := proportional_analytic s d q K j cd n y k compact pC z
    exact cd_poincare s d q K mass j cd n y k w hr c

variable [Nonempty X] {u : ℝ → X → ℝ} {T : ℝ}

/-- The unique heat-potential representative satisfies the form Li–Yau
inequality and the full signed-curvature estimate along gradient flows. -/
example (jT : 0 < T) (v : letI := s.locallyFinite; (A.form μ).PositiveWeak T u) :
    letI := s.locallyFinite
    letI := s.full
    let b := dimensionFactor κ ρ
    ∃ τ : Measure X, PositiveTrace μ p (Ioo 0 T) u τ ∧
      (∀ η, PositiveTrace μ p (Ioo 0 T) u η → η = τ) ∧
      let U := fun t x => ∫ y, p t x y ∂τ
      (A.dirichlet s).SolutionLY (A.isClosure s).dominant T
        (BG.A b N) (BG.A b N * max 0 (-ρ₁)) (BG.delta b) u U ∧
      ∀ t ∈ Ioo 0 T, ∀ x, A.TwoAt Z U t ((2*ρ/3)*t)
        (BG.coeff b (-ρ₁) t) (BG.errorTerm b N (-ρ₁) t) x := by
  obtain ⟨w,mass⟩ := proportional_analytic s d q K j cd n y k compact pC z
  exact cd_weak s d q K mass j cd n y k w jT v

omit compact pC z in
example (bumps : ∃ B, A.Bumps s B) (jT : 0 < T) (v : letI := s.locallyFinite; (A.form μ).PositiveWeak T u) :
    letI := s.locallyFinite
    letI := s.full
    let b := dimensionFactor κ ρ
    ∃ τ : Measure X, PositiveTrace μ p (Ioo 0 T) u τ ∧
      (∀ η, PositiveTrace μ p (Ioo 0 T) u η → η = τ) ∧
      let U := fun t x => ∫ y, p t x y ∂τ
      (A.dirichlet s).SolutionLY (A.isClosure s).dominant T
        (BG.A b N) (BG.A b N * max 0 (-ρ₁)) (BG.delta b) u U ∧
      ∀ t ∈ Ioo 0 T, ∀ x, A.TwoAt Z U t ((2*ρ/3)*t)
        (BG.coeff b (-ρ₁) t) (BG.errorTerm b N (-ρ₁) t) x := by
  obtain ⟨w,mass⟩ := (analytic_iff_bumps s d q K j cd n y k).mpr bumps
  exact cd_weak s d q K mass j cd n y k w jT v

omit compact pC z in
example [CompactSpace X] :
    A.GradientBounds Z μ p ∧ (∀ t > 0, ∀ x, (∫ y, p t x y ∂μ) = 1) :=
  proportional_analytic s d q K j cd n y k isCompact_univ (le_refl 0)
    (fun x hx => (hx (mem_univ x)).elim)

end DiffusionSymbol
end
end LiYau
