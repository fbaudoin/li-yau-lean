import LiYau.SymbolRootEnergy

/-! # The short-time square-root quantity is a heat subsolution -/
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
variable (A)
include s
variable [I.Boundaryless]
local notation "G" => A.pair
local notation "L" => A.operator s
variable {ρ₁ N : ℝ}
variable (h : A.BakryEmery s ρ₁ N) (n : 0 < N)
include h n
open Curvature
variable {u : ℝ → X → ℝ} {a B t : ℝ}
  (b : Smooth I (Ioi 0) u)
include b
variable (e : ∀ t > 0, timeD u t = A.operator s (u t))
include e

omit h n in
theorem bern_evolution (a B : ℝ) (i : 0 < t) (x : X) :
    L (A.bern a B u t) x - timeD (A.bern a B u) t x =
      (t-a)^2 * (L (G (u t) (u t)) x - 2*G (u t) (L (u t)) x) +
        (2-2*(t-a))*G (u t) (u t) x := by
  have c := b.slice (show t ∈ Ioi 0 from i)
  have D : CMDiff ∞ ((t-a)^2 • G (u t) (u t)) := contMDiff_const.mul (A.pair_reg c c)
  have T := timeD_has (b t i x)
  have J := (((((hasDerivAt_id' t).sub_const a).pow 2).mul
    (A.pair_time isOpen_Ioi b i x)).add (T.mul T)).add_const (4*B^2+1)
  have Y : timeD (A.bern a B u) t x = _ := J.deriv
  have P : L (A.bern a B u t) = L ((t-a)^2 • G (u t) (u t) + u t * u t) :=
    A.op_translate s (D.add (c.mul c)) _
  rw [P,A.op_add s D (c.mul c),Pi.add_apply,A.op_scale s _ (A.pair_reg c c),
    Pi.smul_apply,smul_eq_mul,A.op_product s c c,Y,e t i]
  norm_num
  ring

omit h in
theorem root_sub_at (i : 0 < t) (x : X) (v : |u t x| ≤ B)
    (j : 2*(t-a) - 2*ρ₁*(t-a)^2 ≤ 1) (H₀ : A.BakryAt s ρ₁ N x) :
    timeD (A.root a B u) t x ≤ L (A.root a B u t) x := by
  let F := A.root a B u
  have c : CMDiff ∞ (F t) := (A.root_smooth a B b).slice i
  have D := timeD_has (A.root_smooth a B b t i x)
  have y : timeD (A.bern a B u) t x = timeD F t x * F t x + F t x * timeD F t x := by
    have H : A.bern a B u = fun r => F r * F r := funext fun r => (A.root_sq _ _ _ _).symm
    rw [H]
    exact (D.mul D).deriv
  have E := A.bern_evolution s b e a B i x
  rw [y,← A.root_sq,A.op_product s c c] at E
  have z := A.root_energy_at s n b i x v a H₀
  have P : 0 < F t x := Real.sqrt_pos.mpr (A.bern_pos _ _ _ _ _)
  apply le_of_mul_le_mul_left _ P
  unfold F at *
  linarith only [E,z,mul_le_mul_of_nonneg_right j (A.pair_nonneg (u t) x),A.pair_nonneg (u t) x]
theorem root_sub (i : 0 < t) (x : X) (v : |u t x| ≤ B)
    (j : 2*(t-a) - 2*ρ₁*(t-a)^2 ≤ 1) :
    timeD (A.root a B u) t x ≤ L (A.root a B u t) x :=
  A.root_sub_at s n b e i x v j (fun f c => h f c x)

end DiffusionSymbol
end
end LiYau
