import LiYau.SymbolFiniteHeat
import LiYau.FormExteriorHeat

/-! # Gaussian tail bounds for the horizontal energy and the solution -/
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
open FormData FormData.IsDirichlet FormData.IsDirichlet.Kernel

/-- The same bound works on every measurable part of the exterior and
throughout the closed positive time interval. -/
def HeatTail (A : DiffusionSymbol I X) (μ : Measure X) (u : ℝ → X → ℝ)
    (o : X) (a T : ℝ) : Prop :=
  ∃ B R₀ : ℝ, 0 ≤ B ∧ 0 < R₀ ∧ ∀ R ≥ R₀, ∀ t ∈ Icc a T, ∀ S : Set X,
    MeasurableSet S → S ⊆ (ball o (2*R+1))ᶜ →
      (Integrable (S.indicator (A.pair (u t) (u t))) μ ∧
        (∫ x, S.indicator (A.pair (u t) (u t)) x ∂μ) ≤ B*exp (-R^2/(4*T))) ∧
      (Integrable (S.indicator (fun x => (u t x)^2)) μ ∧
        (∫ x, S.indicator (fun x => (u t x)^2) x ∂μ) ≤ B*exp (-R^2/(4*T)))

include s
theorem heat_tail (d : A.SubunitDistance) (q : SmoothKernel I p)
    (K : (A.dirichlet s).Kernel p) (c : CMDiff ∞ f) (k : HasCompactSupport f)
    (o : X) {a T : ℝ} (i : 0 < a) : A.HeatTail μ (evolve μ p f) o a T := by
  have := s.full
  let H := A.dirichlet s
  have e := A.isClosure s
  have m := e.intrinsic s d
  obtain ⟨v,_,b,_,_⟩ := A.generator s c k
  let w := (A.form μ).j v
  obtain ⟨r,h⟩ := k.isCompact.isBounded.subset_ball o
  refine ⟨(2/a+4)*‖w‖^2,|r|+1,by positivity,by positivity,?_⟩
  intro R hR t ht S hs sub
  have P : 0 < R := by linarith [abs_nonneg r]
  have z : ∀ᵐ x ∂μ, x ∉ ball o R → w x = 0 := by
    filter_upwards [b] with x hx j
    apply hx.trans
    exact image_eq_zero_of_notMem_tsupport (fun g =>
      j (ball_subset_ball (by linarith [le_abs_self r]) (h g)))
  let u := evolve μ p f t
  have j := i.trans_le ht.1
  have F : ⇑(H.heat t w) =ᵐ[μ] u :=
    (K.heat_version j _).trans (Eventually.of_forall fun x => (K.pair_eq j x b).symm)
  have D : ⇑((A.form μ).j (H.heatLift w t)) =ᵐ[μ] u := K.heatLift_rep H j b
  have U : CMDiff ∞ u := (evolve_smooth (μ:=μ) q c.continuous k).slice j
  have G := (H.localGamma_energy e.dominant D).1
  have g := e.gamma_smooth U
  have Y := H.exterior_heat e.dominant m K o P z i ht.1 ht.2 F U.continuous
  refine ⟨⟨(G.congr g).indicator hs,?_⟩,⟨(FormData.sq_L2 _ F).1.indicator hs,?_⟩⟩
  · rw [integral_indicator hs,← integral_congr_ae (ae_restrict_of_ae g)]
    exact (setIntegral_mono_set G.integrableOn
      (ae_of_all _ (H.localGamma_nonneg e.dominant u)) (Eventually.of_forall sub)).trans Y
  rw [integral_indicator hs]
  have L : (fun x => (H.heat t w x)^2) =ᵐ[μ.restrict S] fun x => (u x)^2 :=
    ae_restrict_of_ae (F.mono fun x hx => congrArg (fun y : ℝ => y^2) hx)
  rw [← integral_congr_ae L]
  apply (H.davies_L2 e.dominant m z hs P.le (by
    intro x hx y hy
    have H₀ : 2*R+1 ≤ dist x o := not_lt.mp (sub hx)
    rw [mem_ball] at hy
    linarith [dist_triangle x y o]) j).trans
  rw [mul_comm _ (exp _)]
  apply mul_le_mul _ _ (sq_nonneg _) (exp_pos _).le
  · rw [exp_le_exp,neg_div,neg_div,neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith [ht.2])
  exact le_mul_of_one_le_left (sq_nonneg _) (by linarith [show 0 < 2/a by positivity])
end DiffusionSymbol
end
end LiYau
