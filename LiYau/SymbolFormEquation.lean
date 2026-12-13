import LiYau.SymbolFormPath

/-! # Testing a classical divergence-form equation against localized form tests -/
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
variable {A} [BorelSpace X] [IsLocallyFiniteMeasure μ]
  [FiniteDimensional ℝ E] [LocallyCompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace E] [BorelSpace E] {ν : Measure E} [ν.IsAddHaarMeasure]
  (s : SmoothDensity I μ ν)
include s
variable [I.Boundaryless] {u : ℝ → X → ℝ} {K O : Set X} {J L : Set ℝ}
local notation "P" => ModelWithCorners.prod 𝓘(ℝ,ℝ) I
local notation "S" => 𝓘(ℝ,ℝ)
open Curvature

omit [I.Boundaryless] in
theorem by_parts (c : CMDiff ∞ f) (k : HasCompactSupport f) {a : A.Space μ}
    (e : ⇑((A.form μ).j a) =ᵐ[μ] f) (b : A.Space μ) :
    (A.form μ).energy a b = -(∫ x, A.operator s f x * (A.form μ).j b x ∂μ) := by
  obtain ⟨u,v,j,r,w,h,l⟩ := A.generator s c k
  have E : w = a := (A.dirichlet s).injective (h.trans (Lp.ext (j.trans e.symm)))
  subst w
  rw [l,inner_neg_left,real_inner_comm,VectorForm.pairing r]

omit [I.Boundaryless] in
theorem form_equation {a : ℝ → A.Space μ}
    (c : ContMDiff P S ∞ u.uncurry) (k : IsCompact K)
    (z : ∀ s, ∀ y ∉ K, u s y = 0) (l : ContDiff ℝ ∞ a)
    (e : ∀ s, ⇑((A.form μ).j (a s)) =ᵐ[μ] u s) (h : IsCompact J)
    (q : ∀ t ∈ J, ∀ x ∈ O, dt u t x = A.operator s (u t) x) :
    (A.form μ).Equation J O a := by
  apply FormData.equation_of_slice l h
  intro t i v hv
  obtain ⟨W,_,j,n⟩ := hv
  have b : CMDiff ∞ (u t) := fun y => (c (t,y)).comp y
    (contMDiffAt_const.prodMk contMDiffAt_id)
  have w : HasCompactSupport (u t) := HasCompactSupport.of_support_subset_isCompact k
    (fun y hy => by_contra fun m => hy (z t y m))
  rw [FormData.mass_eq,by_parts s b w (e t),← sub_eq_add_neg,sub_eq_zero]
  apply integral_congr_ae
  filter_upwards [form_path_deriv c k z l e t,n] with y hy hn
  by_cases r : y ∈ W
  · rw [hy,q t (interior_subset i) y (j r)]
  rw [hn r,mul_zero,mul_zero]


end DiffusionSymbol
end
end LiYau
