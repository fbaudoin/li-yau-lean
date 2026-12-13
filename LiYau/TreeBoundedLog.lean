import LiYau.TreeHarmonicShift

/-! # Oscillation of a bounded harmonic function via a translated logarithm -/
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



variable {M : ℝ}

include L m P hK
theorem Radial.shift_lip (c : Continuous f) (n : ∀ x, 0 ≤ f x) (e : ⇑(D.j a) =ᵐ[μ] f)
    (l : ∀ v, D.Test (ball z (7*s/2)) v → D.energy a v = 0)
    (p : 0 < s) (i : s ≤ R/2) (j : 0 < M) (b : ∀ x ∈ ball z (s/2), f x ≤ 3*M) :
    LipschitzOnWith (4 * logCost K * M / s).toNNReal (fun x => f x - 2*M) (ball z (s/2)) := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  have X₁ := mem_ball.mp hx
  have Y₁ := mem_ball.mp hy
  have o : dist x y < s := by linarith [dist_triangle x z y,dist_comm y z]
  obtain ⟨χ,u,q,k,t,r,w,d₁⟩ := cutoff h d m L x p (by linarith)
  have t₁ : tsupport χ ⊆ ball z (7*s/2) := by
    intro v hv
    exact mem_ball.mpr (by linarith [dist_triangle v x z,mem_ball.mp (t hv)])
  have h₁ := P.log_bound c n e l q k t₁ r w j o
  have h₂ := log_back (add_pos_of_nonneg_of_pos (n x) j) (add_pos_of_nonneg_of_pos (n y) j)
    (show f x + M ≤ 4*M by linarith [b x hx]) (by linarith [b y hy])
  have h₃ : |log (f x + M) - log (f y + M)| ≤ logCost K / s * dist x y := by
    unfold logCost
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_right_comm,le_div_iff₀ (by positivity)]
    exact h₁.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left d₁
      (by norm_num : (0:ℝ) ≤ 4)) dist_nonneg).trans_eq (by ring))
  rw [Real.dist_eq,sub_sub_sub_cancel_right,Real.coe_toNNReal _ (by unfold logCost; positivity)]
  rw [add_sub_add_right_eq_sub] at h₂
  exact h₂.trans ((mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ 4*M)).trans_eq (by ring))

end Tree
end
end LiYau
