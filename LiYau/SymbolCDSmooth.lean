import LiYau.SymbolCDWeak
import LiYau.SymbolWeak
import LiYau.FormWeakIffLY

/-! # The full signed-curvature inequality for positive classical solutions -/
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
  (mass : ∀ t > 0, ∀ x, (∫ y, p t x y ∂μ) = 1)
  (j : (A.calculus s Z).Commutes) (cd : (A.calculus s Z).CD (-ρ₁) ρ κ N)
  (n : 0 < N) (y : 0 < ρ) (k : 0 ≤ κ)
  (w : A.GradientBounds Z μ p)
include mass j cd n y k w
variable [Nonempty X] {u : ℝ → X → ℝ} {T : ℝ}
open Curvature
variable (c : Smooth I (Ioo 0 T) u)
  (e : ∀ t ∈ Ioo 0 T, timeD u t = A.operator s (u t))
  (v : ∀ t ∈ Ioo 0 T, ∀ x, 0 < u t x)
include c e v

theorem cd_smooth {t : ℝ} (i : t ∈ Ioo 0 T) (x : X) :
    let b := dimensionFactor κ ρ
    let g := log ∘ u t
    A.pair g g x + (2*ρ/3)*t * Z.pair g g x ≤
      BG.coeff b (-ρ₁) t * deriv (fun s => log (u s x)) t + BG.errorTerm b N (-ρ₁) t := by
  have := s.locallyFinite
  have := s.full
  obtain ⟨τ,_,_,l,h⟩ := cd_weak s d q K mass j cd n y k w (i.1.trans i.2)
    (positive_of_smooth s c e v)
  have a := l.agree _ (fun z hz => (c _ hz.1 _).continuousAt.continuousWithinAt)
  have atime : (fun x => ∫ y, p t x y ∂τ) = u t := a i
  have H := h t i x
  have b : CMDiff ∞ (log ∘ u t) := fun z =>
    (Real.contDiffAt_log.mpr (v t i z).ne').contMDiffAt.comp z (c.slice i z)
  have r : 0 < t := i.1
  have P' := (A.two_iff (by rw [atime];exact b) (by positivity)).mp H
  have E : (fun r => log (∫ y, p r x y ∂τ)) =ᶠ[𝓝 t] fun r => log (u r x) :=
    (isOpen_Ioo.eventually_mem i).mono fun r hr => congrArg log (congrFun (a hr) x)
  rw [atime,E.deriv_eq] at P'
  exact P'
theorem cd_smooth_nonnegative (r : 0 ≤ ρ₁) {t : ℝ} (i : t ∈ Ioo 0 T) (x : X) :
    let b := dimensionFactor κ ρ
    let g := log ∘ u t
    A.pair g g x + (2*ρ/3)*t * Z.pair g g x ≤
      b * deriv (fun s => log (u s x)) t + N*b^2/(2*t) := by
  have B := cd_smooth s d q K mass j (ρ₁:=0)
    (Curvature.Calculus.lower_curvature cd (neg_le_neg r)) n y k w c e v i x
  simpa only [BG.coeff,BG.errorTerm,neg_zero,mul_zero,zero_mul,zero_div,zero_add,
    add_zero,zero_pow (by decide : 2 ≠ 0)] using B

end DiffusionSymbol
end
end LiYau
