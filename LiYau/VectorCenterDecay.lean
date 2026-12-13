import LiYau.VectorPositiveTime

/-! # Decay modulo constants for the actual form heat flow -/
open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau.VectorForm
noncomputable section
variable {E H X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  [Fintype ι] {V : ι → Field I X} {A : ι → X → ℝ}
  [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
  [FiniteDimensional ℝ E] [LocallyCompactSpace X] [SecondCountableTopology X]
  [μ.Regular] [μ.IsOpenPosMeasure] [CompactSpace X]
  {f : X → ℝ} {r : ℝ}
open FormData.IsDirichlet
variable (B : ∀ i, Adjoint μ (V i) (A i))
  {p : ℝ → X → X → ℝ} (K : (dirichlet μ V (adjointsOf B)).Kernel p)
  [I.Boundaryless] {s t : ℝ}
local notation "H₂" => Lp ℝ 2 μ
local notation "D₁" => (dirichlet μ V (adjointsOf B))
local notation "d₁" => (dominant (adjointsOf B))
include B K

theorem centered_decay [Nontrivial X] (w : SubunitDistance V)
    (l : IsLeast (form μ V).positiveSpectrum r) (ht : 0 < t) (v : H₂) :
    ∃ (g : H₂) (a : ℝ), ‖g‖ ≤ exp (-(r*t)) * ‖v‖ ∧
      ⇑g =ᵐ[μ] fun x => (D₁).heat t v x - a := by
  let G := (K.intrinsicGradient _ _ (w.intrinsic (adjointsOf B))).borel
  let _ := G.finite_compact
  obtain ⟨lam,i,d,_⟩ := G.compact_spectral_theorem
  have e : G.PositiveEigenvalues = (form μ V).positiveSpectrum :=
    K.compact_spectrum _ _ (w.intrinsic (adjointsOf B))
  rw [e] at i
  have j := i.unique l
  subst lam
  let a := inner ℝ G.unitFn v / ‖G.unitFn‖^2
  have c : ⇑(G.orbit v t) =ᵐ[μ] ⇑((D₁).heat t v) := by
    refine (G.orbit_ae v ht).trans ?_
    have m := K.intrinsicHeat_kernel _ _ (w.intrinsic (adjointsOf B))
    exact ((m.heat_version ht v).trans
      (Eventually.of_forall fun x => (m.pair_eq ht x (v := v) EventuallyEq.rfl).symm)).symm
  refine ⟨G.orbit v t - G.project v,a,G.centered_bound d t ht.le v,?_⟩
  have q : ⇑(G.project v) =ᵐ[μ] fun _ => a := by
    change ⇑(a • G.unitFn) =ᵐ[μ] _
    filter_upwards [Lp.coeFn_smul a G.unitFn,G.unit_ae] with x p h
    rw [p,Pi.smul_apply,h,smul_eq_mul,mul_one]
  filter_upwards [Lp.coeFn_sub (G.orbit v t) (G.project v),c,q] with x b m j
  exact b.trans (congrArg₂ (fun u v : ℝ => u-v) m j)

theorem compact_mass (w : SubunitDistance V) (ht : 0 < t) (x : X) :
    (∫ y, p t x y ∂μ) = 1 := by
  let G := (K.intrinsicGradient _ _ (w.intrinsic (adjointsOf B))).borel
  have e : G.p t = p t := K.intrinsicHeat_pos_eq _ _ (w.intrinsic (adjointsOf B)) ht
  rw [← e]
  exact G.compact_mass t ht x

end
end LiYau.VectorForm
