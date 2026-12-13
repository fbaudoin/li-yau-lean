import LiYau.TreeLogLip

/-! # Cheng–Yau from radial resistance and a linear volume upper bound -/
open Set Filter Topology MeasureTheory Metric
open scoped ENNReal NNReal
namespace LiYau
noncomputable section
namespace Tree
variable {X : Type*} [MetricSpace X] {x y z u v : X} {r s : ℝ}
open FormData.IsDirichlet
variable {F : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} (h : D.IsDirichlet)
  [LocallyCompactSpace X] [SecondCountableTopology X] [BorelSpace X]
  [μ.Regular] [SigmaFinite μ] (d : h.EnergyDominant)


open Band
variable {f χ : X → ℝ} {a b : F} {U : Set X} {ε δ : ℝ}
variable [μ.IsOpenPosMeasure] [ProperSpace X] {h d} (P : Radial h d)
open Real
variable {v : X → ℝ}
variable (m : h.Intrinsic d) {R K : ℝ} (L : LinearGrowth μ R K) (hK : 0 ≤ K)


include P L m hK

theorem Radial.cheng_yau : h.HasCY d R (4 * logCost K) := by
  intro o r hr j u g n
  apply patch_ae
  intro z hz
  let s := r/4
  have p : 0 < s := by unfold s; positivity
  have l : 3*s ≤ 2*R := by unfold s; linarith
  have b : closure (ball z (3*s)) ⊆ ball o (2*r) := by
    intro x hx
    have a := mem_closedBall.mp (closure_ball_subset_closedBall hx)
    apply mem_ball.mpr
    unfold s at *
    linarith [mem_ball.mp hz,dist_triangle x z o]
  obtain ⟨f,a,c,v,e,t,k⟩ := P.harmonic g n b (by positivity)
  have w := P.log_lip m L hK c v e t p l
  let W := ball z (s/4)
  let V := W ∩ {y | 0 < f y}
  have oV : IsOpen V := isOpen_ball.inter (isOpen_lt continuous_const c)
  have i : W ⊆ ball z (3*s) := ball_subset_ball (by linarith)
  have q := (h.intrinsic_rademacher d m oV w).2
  have y : log ∘ f =ᵐ[μ.restrict V] (fun x => log (u x)) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset
      (show V ⊆ ball z (3*s) from inter_subset_left.trans i) k] with x hx
    exact congrArg log hx
  have E : h.localGamma d (log ∘ f) =ᵐ[μ.restrict V]
      h.localGamma d (fun x => log (u x)) := by
    apply h.localGamma_local d oV (c := 0)
    simpa only [add_zero] using (ae_restrict_iff' oV.measurableSet).mp y
  refine ⟨W,isOpen_ball,mem_ball_self (by positivity),?_⟩
  filter_upwards [ae_restrict_mem (show IsOpen W from isOpen_ball).measurableSet,
    ae_restrict_of_ae_restrict_of_subset i k,ae_restrict_of_ae n,
    ae_restrict_of_ae ((ae_restrict_iff' oV.measurableSet).mp q),
    ae_restrict_of_ae ((ae_restrict_iff' oV.measurableSet).mp E)] with x hx he hn hq hE
  have a₁ : x ∈ V := ⟨hx,(hn (b (subset_closure (i hx)))).trans_eq he.symm⟩
  rw [← hE a₁]
  refine (sqrt_le_sqrt (hq a₁)).trans_eq ?_
  have h₀ : 0 ≤ logCost K / s := by unfold logCost; positivity
  rw [Real.coe_toNNReal _ h₀,sqrt_sq h₀]
  unfold s
  ring

end Tree
end
end LiYau
