import LiYau.SymbolBEDual

/-! # A positive Bernstein quantity for the heat equation -/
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
variable {v : X → ℝ}
local notation "G" => A.pair
variable {B a t r : ℝ} {u : ℝ → X → ℝ}
open Curvature

def bern (a B : ℝ) (u : ℝ → X → ℝ) (r : ℝ) :=
  ((r-a)^2 • G (u r) (u r) + (u r)*(u r)) + (fun _ => 4*B^2+1)

def root (a B : ℝ) (u : ℝ → X → ℝ) (r : ℝ) (x : X) :=
  √(A.bern a B u r x)

theorem bern_pos (a B : ℝ) (u : ℝ → X → ℝ) (r : ℝ) (x : X) :
    0 < A.bern a B u r x := by
  change 0 < (r-a)^2 * G (u r) (u r) x + u r x * u r x + (4*B^2+1)
  rw [← sq]
  have := A.pair_nonneg (u r) x
  positivity

theorem root_sq (a B : ℝ) (u : ℝ → X → ℝ) (r : ℝ) :
    A.root a B u r * A.root a B u r = A.bern a B u r := by
  funext x
  exact Real.mul_self_sqrt (A.bern_pos a B u r x).le

variable [FiniteDimensional ℝ E] [LocallyCompactSpace X] [SecondCountableTopology X]
    [I.Boundaryless]

theorem root_smooth (a B : ℝ) (b : Smooth I (Ioi 0) u) :
    Smooth I (Ioi 0) (A.root a B u) := by
  intro t i x
  have C : ContMDiffAt (𝓘(ℝ,ℝ).prod I) 𝓘(ℝ,ℝ) ∞
      (A.bern a B u).uncurry (t,x) :=
    ((((contMDiffAt_fst.sub contMDiffAt_const).pow 2).mul
      (A.pair_smooth isOpen_Ioi b t i x)).add ((b t i x).mul (b t i x))).add contMDiffAt_const
  exact (Real.contDiffAt_sqrt (A.bern_pos a B u t x).ne').contMDiffAt.comp (t,x) C

omit [FiniteDimensional ℝ E] [LocallyCompactSpace X] [SecondCountableTopology X]
    [I.Boundaryless] in
theorem bern_cross (c : CMDiff ∞ f) (d : CMDiff ∞ g) (x : X) :
    2 * f x * G g f x ≤ G f f x / 4 + 4*(f x)^2 * G g g x := by
  have b := A.pair_nonneg (f + (-4*f x) • g) x
  have l : CMDiff ∞ ((-4*f x) • g) := contMDiff_const.mul d
  rw [A.pair_plus (c.add l) c l,A.pair_comm _ f,A.pair_comm _ ((-4*f x) • g),
    A.pair_plus c c l,A.pair_plus l c l,A.pair_scale c d,A.pair_scale l d,
    A.pair_comm ((-4*f x) • g) g,A.pair_comm ((-4*f x) • g) f,A.pair_scale d d,A.pair_scale c d,A.pair_comm f g] at b
  linarith
end DiffusionSymbol
end
end LiYau
