import LiYau.SymbolBernstein

/-! # The gradient term after taking a square root -/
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

omit h in
theorem bern_dual_at (i : 0 < t) (x : X) (v : |u t x| ≤ B)
    (a : ℝ) (d : CMDiff ∞ g) (H₀ : A.BakryAt s ρ₁ N x) :
    G g (A.bern a B u t) x ≤
      (t-a)^2 * (L (G (u t) (u t)) x / 2 - G (u t) (L (u t)) x - ρ₁ * G (u t) (u t) x) +
        G (u t) (u t) x / 4 + A.bern a B u t x * G g g x := by
  have c := b.slice (show t ∈ Ioi 0 from i)
  have D : CMDiff ∞ ((t-a)^2 • G (u t) (u t)) := contMDiff_const.mul (A.pair_reg c c)
  have E := A.bochner_dual_at s n c d x H₀
  have P := A.bern_cross c d x
  have J := sq_le_sq.mpr (v.trans (le_abs_self B))
  have U : G g (A.bern a B u t) x =
      (t-a)^2 * G g (G (u t) (u t)) x + 2 * u t x * G g (u t) x := by
    change G g (fun z => ((t-a)^2 • G (u t) (u t) + u t * u t) z + (4*B^2+1)) x = _
    rw [A.pair_translate (D.add (c.mul c)),A.pair_plus d D (c.mul c),
      A.pair_scale d (A.pair_reg c c),A.pair_leibniz d c c]
    ring
  rw [U]
  simp only [bern,Pi.add_apply,Pi.mul_apply,Pi.smul_apply,smul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_left E (sq_nonneg (t-a)),P,
    mul_le_mul_of_nonneg_right J (A.pair_nonneg g x),
    mul_nonneg (sq_nonneg (u t x)) (A.pair_nonneg g x),A.pair_nonneg g x]

theorem bern_dual (i : 0 < t) (x : X) (v : |u t x| ≤ B)
    (a : ℝ) (d : CMDiff ∞ g) :
    G g (A.bern a B u t) x ≤
      (t-a)^2 * (L (G (u t) (u t)) x / 2 - G (u t) (L (u t)) x - ρ₁ * G (u t) (u t) x) +
        G (u t) (u t) x / 4 + A.bern a B u t x * G g g x :=
  A.bern_dual_at s n b i x v a d (fun f c => h f c x)

omit h in
theorem root_energy_at (i : 0 < t) (x : X) (v : |u t x| ≤ B) (a : ℝ) (H₀ : A.BakryAt s ρ₁ N x) :
    G (A.root a B u t) (A.root a B u t) x ≤
      (t-a)^2 * (L (G (u t) (u t)) x / 2 - G (u t) (L (u t)) x - ρ₁ * G (u t) (u t) x) +
        G (u t) (u t) x / 4 := by
  let F := A.root a B u t
  have c : CMDiff ∞ F := (A.root_smooth a B b).slice i
  have p : 0 < F x := Real.sqrt_pos.mpr (A.bern_pos _ _ _ _ _)
  let r := (F x)⁻¹
  have d : CMDiff ∞ (r • F) := contMDiff_const.mul c
  have E := A.bern_dual_at s n b i x v a d H₀
  rw [← A.root_sq, A.pair_leibniz d c c,A.pair_scale d c r] at E
  have z : G (r • F) F x = r * G F F x := by rw [A.pair_comm,A.pair_scale c c]
  have y : F x * (r * G F F x) = G F F x := by unfold r;rw [mul_inv_cancel_left₀ p.ne']
  have w : (F*F) x * (r * (r * G F F x)) = G F F x := by
    rw [Pi.mul_apply]
    unfold r
    field_simp
  rw [z,y,w] at E
  linarith only [E]
theorem root_energy (i : 0 < t) (x : X) (v : |u t x| ≤ B) (a : ℝ) :
    G (A.root a B u t) (A.root a B u t) x ≤
      (t-a)^2 * (L (G (u t) (u t)) x / 2 - G (u t) (L (u t)) x - ρ₁ * G (u t) (u t) x) +
        G (u t) (u t) x / 4 :=
  A.root_energy_at s n b i x v a (fun f c => h f c x)

end DiffusionSymbol
end
end LiYau
