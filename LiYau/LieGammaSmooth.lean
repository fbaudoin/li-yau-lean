import LiYau.LieGamma

/-! # Identifying the energy density for smooth functions without support restrictions -/
open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau
noncomputable section
variable {E H X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [Group X] [LieGroup I ∞ X]
  {v : GroupLieAlgebra I X} [Fintype ι] {V : ι → GroupLieAlgebra I X}
  {f g : X → ℝ} {x : X}
namespace FormData.IsDirichlet
variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} {h : D.IsDirichlet} {p : ℝ → X → X → ℝ}
  {a b : F}
variable [FiniteDimensional ℝ E] [SecondCountableTopology X] [LocallyCompactSpace X]
  [μ.Regular] [SigmaFinite μ] (d : h.EnergyDominant)
namespace HorizontalForm
variable (B : HorizontalForm D V)
include B

theorem gamma_smooth [ProperSpace X] (c : CMDiff ∞ f) :
    h.localGamma d f =ᵐ[μ] horizontalPair V f f := by
  have q (n : ℕ) : ∀ᵐ x ∂μ, x ∈ ball (1:X) n → h.localGamma d f x = horizontalPair V f f x := by
    obtain ⟨g,i,_,s,j⟩ := exists_contMDiff_support_eq_eq_one_iff I
      (isOpen_ball (x:=(1:X)) (ε:=(n:ℝ)+1)) (isClosed_closedBall (x:=(1:X)) (ε:=(n:ℝ)))
      (closedBall_subset_ball (by linarith))
    have k : HasCompactSupport g := HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (1:X) ((n:ℝ)+1)) (s.subset.trans ball_subset_closedBall)
    have e : EqOn f (g*f) (ball (1:X) n) := by
      intro x hx
      rw [Pi.mul_apply,(j x).mp (ball_subset_closedBall hx),one_mul]
    rw [← ae_restrict_iff' measurableSet_ball]
    have l := h.localGamma_local d isOpen_ball (f:=f) (g:=g*f) (c:=0)
      (Eventually.of_forall fun x hx => by rw [e hx,add_zero])
    filter_upwards [l,ae_restrict_of_ae (B.gamma_core d (i.mul c) k.mul_right),
      ae_restrict_mem measurableSet_ball] with x hx hy hz
    rw [hx,hy]
    have a : f =ᶠ[𝓝 x] g*f := Filter.mem_of_superset (isOpen_ball.mem_nhds hz) (fun _ hw => e hw)
    simp only [horizontalPair,horizontal_congr _ a]
  filter_upwards [ae_all_iff.mpr q] with x hx
  obtain ⟨n,hn⟩ := exists_nat_gt (dist x (1:X))
  exact hx n hn

end HorizontalForm
end FormData.IsDirichlet
end
end LiYau
