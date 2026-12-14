import LiYau.SymbolShellGrowth

/-! # Proper projections intertwining horizontal generators outside a compact set -/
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
variable [I.Boundaryless]

omit [I.Boundaryless] in
theorem height_outside {D : Set X} (k : IsCompact D) (c : CMDiff ∞ f)
    (h : ∀ r : ℝ, IsCompact {x | f x ≤ r}) (l : ∀ x, 1 ≤ f x)
    {B : ℝ} (w : ∀ x ∉ D, -B ≤ A.operator s f x ∧ A.pair f f x ≤ B) :
    A.HasHeight s := by
  obtain ⟨M,m⟩ := k.exists_bound_of_continuousOn (A.op_smooth s c).continuous.continuousOn
  obtain ⟨N,n⟩ := k.exists_bound_of_continuousOn (A.pair_continuous c c).continuousOn
  refine ⟨f,|B|+|M|+|N|,by positivity,c,h,fun x => ⟨l x,?_⟩⟩
  by_cases i : x ∈ D
  · have P := (m x i).trans (le_abs_self M)
    have Q := (n x i).trans (le_abs_self N)
    rw [Real.norm_eq_abs] at P Q
    constructor <;> linarith [(abs_le.mp P).1,(abs_le.mp Q).2,abs_nonneg B,abs_nonneg M,abs_nonneg N]
  constructor <;> linarith [(w x i).1,(w x i).2,le_abs_self B,abs_nonneg M,abs_nonneg N]

variable {E' H' Y : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  [MetricSpace Y] [ChartedSpace H' Y] [IsManifold J ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {η : Measure Y}
  [FiniteDimensional ℝ E'] [LocallyCompactSpace Y] [SecondCountableTopology Y]
  [MeasurableSpace E'] [BorelSpace E'] {τ : Measure E'} [τ.IsAddHaarMeasure]
  [J.Boundaryless] {B : DiffusionSymbol J Y} (t : SmoothDensity J η τ)
  {φ : X → Y} (smooth : ContMDiff I J ∞ φ)
  (proper : ∀ S : Set Y, IsCompact S → IsCompact (φ ⁻¹' S))
  {D : Set X} (compact : IsCompact D) {speed : X → ℝ} {M : ℝ}
  (bound : ∀ x ∉ D, 0 ≤ speed x ∧ speed x ≤ M)
  (inter : ∀ x ∉ D, ∀ g : Y → ℝ, CMDiff ∞ g →
    A.operator s (g ∘ φ) x = speed x * B.operator t g (φ x))

omit [I.Boundaryless] [J.Boundaryless] in
include t smooth inter in
theorem projection_energy {g : Y → ℝ} (c : CMDiff ∞ g) (i : x ∉ D) :
    A.pair (g ∘ φ) (g ∘ φ) x = speed x * B.pair g g (φ x) := by
  have P := inter x i _ (c.mul c)
  change A.operator s ((g ∘ φ)*(g ∘ φ)) x = _ at P
  rw [A.op_product s (c.comp smooth) (c.comp smooth),inter x i g c,B.op_product t c c,
    Function.comp_apply] at P
  linarith only [P]

include t smooth inter proper compact bound
omit [I.Boundaryless] [J.Boundaryless] in
theorem projection_height (h : B.HasHeight t) : A.HasHeight s := by
  obtain ⟨g,C,p,c,k,w⟩ := h
  apply height_outside s compact (c.comp smooth) (fun r => proper _ (k r)) (fun x => (w _).1)
    (B:=M*C)
  intro x i
  rw [inter x i _ c,projection_energy s t smooth inter c i]
  obtain ⟨a,b⟩ := bound x i
  obtain ⟨_,l,u⟩ := w (φ x)
  constructor
  · linarith only [mul_le_mul_of_nonneg_left l a,mul_le_mul_of_nonneg_right b p]
  exact (mul_le_mul_of_nonneg_left u a).trans (mul_le_mul_of_nonneg_right b p)

variable [CompleteSpace X] {p : ℝ → X → X → ℝ}
  (d : A.SubunitDistance) (q : SmoothKernel I p)
  (K : letI := s.locallyFinite; (A.dirichlet s).Kernel p)
  {b N R : ℝ}
open FormData.IsDirichlet FormData.IsDirichlet.Kernel
include K d q
variable {Z : DiffusionSymbol I X} {ρ κ ρ₁ : ℝ}
  (j : (A.calculus s Z).Commutes) (cd : (A.calculus s Z).CD (-ρ₁) ρ κ N)
  (n : 0 < N) (y : 0 < ρ) (k : 0 ≤ κ)
include j cd n y k

omit [J.Boundaryless] in
theorem projection_analytic (h : B.HasHeight t) :
    A.GradientBounds Z μ p ∧ (∀ r > 0, ∀ x, (∫ y, p r x y ∂μ) = 1) :=
  (analytic_iff_height s d q K j cd n y k).mpr
    (projection_height s t smooth proper compact bound inter h)

theorem projection_bakry [CompleteSpace Y] {p' : ℝ → Y → Y → ℝ}
    (d' : B.SubunitDistance) (q' : SmoothKernel J p')
    (K' : letI := t.locallyFinite; (B.dirichlet t).Kernel p')
    {r N' : ℝ} (h : B.BakryEmery t r N') (u : 0 < N') :
    A.GradientBounds Z μ p ∧ (∀ r > 0, ∀ x, (∫ y, p r x y ∂μ) = 1) := by
  obtain ⟨a,b,L⟩ := cd_li_yau t d' q' K' (bakry_conservative t d' q' K' h u)
    (trivial_commutes B t) (ordinary_cd t h) u one_pos le_rfl
    (trivial_bounds (heat_gradient t d' q' K' h u))
  obtain ⟨_,W⟩ := ly_bumps t d' q' K' a (mul_nonneg a.le (le_max_left _ _))
    (zero_lt_one.trans_le b) L
  exact projection_analytic s t smooth proper compact bound inter d q K j cd n y k (W.height t)
end DiffusionSymbol
end
end LiYau
