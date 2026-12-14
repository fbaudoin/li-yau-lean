import LiYau.SymbolEnergyPass
import LiYau.SymbolSquareGraph

/-! # Restarting the estimates after a positive time -/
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

open Curvature
variable [I.Boundaryless]

variable [IsLocallyFiniteMeasure μ] {p : ℝ → X → X → ℝ}
  (K : (A.dirichlet s).Kernel p) {a t M : ℝ}
open FormData FormData.IsDirichlet FormData.IsDirichlet.Kernel
include s K

omit [I.Boundaryless] in
theorem evolve_add (i : 0 < a) (l : a < t) (b : MemLp f 2 μ) :
    evolve μ p (evolve μ p f (t-a)) a = evolve μ p f t := by
  have := s.full
  let H := A.dirichlet s
  have L := sub_pos.mpr l
  have P := K.pair_version b L
  have Q : ⇑(H.heat a (H.heat (t-a) (b.toLp f))) =ᵐ[μ] evolve μ p (evolve μ p f (t-a)) a :=
    (K.heat_version i _).trans (Eventually.of_forall fun x => (K.pair_eq i x P).symm)
  rw [← H.heat_add i.le L.le,add_sub_cancel] at Q
  exact Measure.eq_of_ae_eq (Q.symm.trans (K.pair_version b (i.trans l)))
    (K.pair_continuous i P) (K.pair_continuous (i.trans l) b.coeFn_toLp)

theorem restart_sequence (i : 0 < a) (l : a < t) (c : CMDiff ∞ f) (k : HasCompactSupport f)
    (q : SmoothKernel I p) (e : GraphSize μ M (evolve μ p f (t-a))) :
    ∃ v : ℕ → X → ℝ, (∀ n, CMDiff ∞ (v n)) ∧ (∀ n, HasCompactSupport (v n)) ∧
      (∀ n, GraphSize μ M (v n)) ∧
      ∀ x, Tendsto (fun n => evolve μ p (v n) a x) atTop (𝓝 (evolve μ p f t x)) := by
  have := s.full
  let u := evolve μ p f (t-a)
  have L := (evolve_smooth (μ:=μ) q c.continuous k).slice (sub_pos.mpr l)
  choose χ h Kχ _ v r using fun n =>
    bump I (isCompact_compactCovering X n) isOpen_univ (subset_univ _)
  have V (n) (x) : |χ n x| ≤ 1 := by rw [abs_of_nonneg (v n x).1]; exact (v n x).2
  have P (n x) : |χ n x * u x| ≤ |u x| := by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (V n x)
  refine ⟨fun n => χ n*u,fun n => (h n).mul L,fun n => (Kχ n).mul_right,?_,?_⟩
  · intro n
    have I : Integrable (fun x => ((χ n*u) x)^2) μ := by
      apply (((h n).mul L).continuous.pow 2).integrable_of_hasCompactSupport
      simp only [sq]
      exact (Kχ n).mul_right.mul_right
    refine ⟨fun x => (P n x).trans (e.1 x),I,le_trans ?_ e.2.2⟩
    apply integral_mono I e.2.1
    intro x
    exact sq_le_sq.mpr (P n x)
  intro x
  rw [← evolve_add s K i l (c.continuous.memLp_of_hasCompactSupport k)]
  unfold evolve
  have C : Continuous (p a x) := (K.spatial _ i).comp (continuous_const.prodMk continuous_id)
  have J : MemLp u 2 μ := (memLp_two_iff_integrable_sq L.continuous.aestronglyMeasurable).mpr e.2.1
  apply tendsto_integral_of_dominated_convergence (fun y => |p a x y * u y|)
    (fun n => (C.mul ((h n).mul L).continuous).aestronglyMeasurable) ((K.mem i x).integrable_mul J).abs
  · intro n
    filter_upwards with y
    rw [Pi.mul_apply,Real.norm_eq_abs,abs_mul,abs_mul]
    exact mul_le_mul_of_nonneg_left (P n y) (abs_nonneg _)
  filter_upwards with y
  obtain ⟨n,hn⟩ := mem_iUnion.mp (show y ∈ ⋃ n, compactCovering X n by
    rw [iUnion_compactCovering]; trivial)
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop n] with m hm
  simp only [Pi.mul_apply,show χ m y = 1 from (r _ _ (compactCovering_subset _ hm hn)).self_of_nhds,one_mul]
  rfl
end DiffusionSymbol
end
end LiYau
