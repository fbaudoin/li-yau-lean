import LiYau.CDFlowFlat
import LiYau.CDKernel

/-! # The classical kernel coefficient for the heat evolution along compact commuting flows -/
open Set Filter Topology MeasureTheory
open scoped CompactlySupported
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {D : FormData μ F}
  [CompleteSpace F] [LocallyCompactSpace X] [SecondCountableTopology X]
  [BorelSpace X] [μ.Regular] (h : D.IsDirichlet)
variable [SigmaFinite μ] (d : h.EnergyDominant)

variable {a : F} {C : ℝ}
  {p : ℝ → X → X → ℝ} (K : h.Kernel p) {s t : ℝ} {f : X → ℝ}

open Real Metric


namespace Kernel
variable {v : Lp ℝ 2 μ} {r α β : ℝ} {o : X}
include K


open scoped Manifold ContDiff
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [ChartedSpace H X] [IsManifold I ∞ X] [μ.IsOpenPosMeasure]

open Curvature
variable [CompactSpace X] {R ρ κ N : ℝ} {B : Calculus I X}
namespace BG


variable {ι : Type*} [Fintype ι] [Nonempty ι] (V : ι → Curvature.Flow I X)
open Curvature.Flow

theorem commuting_kernel
    (e : ∀ i j t s x, (V i).act t ((V j).act s x) = (V j).act s ((V i).act t x))
    (w : SmoothEvolution (plain V) p μ)
    (q : ∀ f : X → ℝ, CMDiff ∞ f → h.localGamma d f =ᵐ[μ] pair V f f) :
    h.HasLY d p ((Fintype.card ι : ℝ)/2) 0 1 := by
  have j : (plain V).Commutes := commute V (fun i : Empty => i.elim) (fun _ i => i.elim)
  have l := of_CD h d K w q j (flat_CD V e) (by positivity) one_pos
  intro t ht x
  have a := K.smooth_to_kernel h d I ht x (l t ht (by norm_num))
  have r : (Fintype.card ι : ℝ) / 2 / t = (Fintype.card ι : ℝ) / (2*t) := by ring
  simpa [r,coeff,errorTerm] using a

end BG
end Kernel
end
end LiYau.FormData.IsDirichlet
