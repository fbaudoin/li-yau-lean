import LiYau.SymbolDenseScalar
import LiYau.SymbolProportional

/-! # Pointwise proportionality and the one-dimensional case -/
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
variable {A} {Z : DiffusionSymbol I X}
  [FiniteDimensional ℝ E] [LocallyCompactSpace X] [SecondCountableTopology X]
  [I.Boundaryless] [Nontrivial X] (d : A.SubunitDistance)

include d in
theorem SubunitDistance.line_ratio (h : Module.finrank ℝ E = 1) (x : X) :
    ∃ r : ℝ, ∀ ξ : TangentSpace I x →L[ℝ] ℝ, Z.map x ξ = r • A.map x ξ := by
  obtain ⟨f,_,p⟩ := d.active x
  let ξ := mvfderiv I f x
  have P : 0 < ξ (A.map x ξ) := p
  have i : A.map x ξ ≠ 0 := fun e => by rw [e,map_zero] at P; exact lt_irrefl _ P
  have m : Module.finrank ℝ (TangentSpace I x) = 1 := h
  obtain ⟨r,j⟩ := exists_smul_eq_of_finrank_eq_one m i (Z.map x ξ)
  refine ⟨r,fun η => ?_⟩
  obtain ⟨a,b⟩ := exists_smul_eq_of_finrank_eq_one m i (Z.map x η - r • A.map x η)
  have L := congrArg ξ b
  simp only [map_sub,map_smul,smul_eq_mul,Z.symm x ξ η,A.symm x ξ η,← j,sub_self] at L
  have H := (mul_eq_zero.mp L).resolve_right P.ne'
  rw [H,zero_smul] at b
  exact sub_eq_zero.mp b.symm

variable [MeasurableSpace X] {μ : Measure X} [BorelSpace X]
  [MeasurableSpace E] [BorelSpace E] {ν : Measure E} [ν.IsAddHaarMeasure]
  (s : SmoothDensity I μ ν) (j : (A.calculus s Z).Commutes)
include d s j

theorem proportional_constant (h : Dense {x | ∃ r : ℝ, ∀ f : X → ℝ, CMDiff ∞ f →
    Z.pair f f x = r*A.pair f f x}) :
    ∃ C ≥ 0, ∀ x, ∀ f g : X → ℝ, Z.pair f g x = C*A.pair f g x := by
  have E : (univ : Set X) ⊆ closure {x | ∃ r : ℝ, ∀ f : X → ℝ, CMDiff ∞ f →
      Z.pair f f x = (trivialSymbol I X).pair f f x + r*A.pair f f x} := by
    simpa only [trivial_pair,zero_add] using (show (univ : Set X) ⊆ _ from fun x _ => h x)
  obtain ⟨a,c,e⟩ := d.ratio E
  have T (x) (ξ : TangentSpace I x →L[ℝ] ℝ) : Z.map x ξ = a x • A.map x ξ := by
    simpa [trivialSymbol] using e x (mem_univ _) ξ
  have Q : A.ScalarOverlap Z a := fun x ξ => ⟨ξ,rfl,T x ξ⟩
  let o := Classical.arbitrary X
  have F (x) (f g : X → ℝ) : Z.pair f g x = a o * A.pair f g x := by
    rw [pair,T,ScalarOverlap.constant s j d (continuousOn_univ.mp c) Q x o,map_smul,smul_eq_mul,pair]
  obtain ⟨f,_,p⟩ := d.active o
  have B := Z.pair_nonneg f o
  rw [F] at B
  exact ⟨_,nonneg_of_mul_nonneg_left B p,F⟩

theorem line_constant (m : Module.finrank ℝ E = 1) :
    ∃ C ≥ 0, ∀ x, ∀ f g : X → ℝ, Z.pair f g x = C*A.pair f g x := by
  apply proportional_constant d s j
  intro x
  obtain ⟨r,e⟩ := d.line_ratio (Z:=Z) m x
  exact subset_closure ⟨r,fun f _ => by rw [pair,e,map_smul,smul_eq_mul,pair]⟩
end DiffusionSymbol
end
end LiYau
