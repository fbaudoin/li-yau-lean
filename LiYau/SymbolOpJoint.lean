import LiYau.SymbolData
import LiYau.VectorWeak

/-! # Smoothness of the divergence operator on smooth families -/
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

omit [IsLocallyFiniteMeasure μ] in
theorem op_joint (A : DiffusionSymbol I X) (c : ContMDiff P S ∞ u.uncurry) :
    ContMDiff P S ∞ (fun z : ℝ × X => A.operator s (u z.1) z.2) := by
  rintro ⟨t,x⟩
  obtain ⟨V,W,B,b,e⟩ := A.op_mixed_near s x
  have a (t) (x) : Joint I u t x := Eventually.of_forall c
  let G := fun i z => (VectorForm.diff (W i) (VectorForm.diff (V i) u)).uncurry z -
    B i z.2 * (VectorForm.diff (V i) u).uncurry z
  have h (i) : ContMDiff P S ∞ (G i) := by
    rintro ⟨r,y⟩
    exact (((a r y).diff (V i)).diff (W i)).self_of_nhds.sub
      (((b i).comp contMDiff_snd _).mul ((a r y).diff (V i)).self_of_nhds)
  have l : ContMDiff P S ∞ (fun z => ∑ i, G i z) :=
    contMDiff_finsetSum (f:=G) fun i _ => h i
  apply (l (t,x)).congr_of_eventuallyEq
  filter_upwards [(continuous_snd.tendsto (t,x)).eventually e] with z hz
  exact hz _ (fun y => (a z.1 y).space)

omit [IsLocallyFiniteMeasure μ] in
theorem op_vanish (A : DiffusionSymbol I X) (c : CMDiff ∞ f) (k : IsCompact K)
    (z : ∀ y ∉ K, f y = 0) (x : X) (i : x ∉ K) : A.operator s f x = 0 := by
  have b : f =ᶠ[𝓝 x] (fun _ => 0) := (k.isClosed.isOpen_compl.eventually_mem i).mono z
  rw [A.op_congr s c contMDiff_const b,Comparison.op_const]
  rfl
end DiffusionSymbol
end
end LiYau
