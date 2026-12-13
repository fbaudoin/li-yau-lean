import LiYau.MathlibAll

/-! # A test-function criterion for L² Sobolev regularity -/
open MeasureTheory FourierTransform TemperedDistribution
open scoped SchwartzMap ContDiff
namespace LiYau.Regularity
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
local notation "μ" => (volume : Measure E)

theorem lp_pair (g : Lp ℂ 2 μ) (φ : 𝓢(E,ℂ)) :
    (g : 𝓢'(E,ℂ)) φ = inner ℂ (star g) (φ.toLp 2 μ) := by
  rw [Lp.toTemperedDistribution_apply,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_star g,φ.coeFn_toLp (p := 2) (by simp) μ] with x a b
  simp [a,b,RCLike.inner_apply]

theorem star_norm (g : Lp ℂ 2 μ) : ‖star g‖ = ‖g‖ := by
  rw [Lp.norm_def,Lp.norm_def,eLpNorm_congr_ae (Lp.coeFn_star g)]
  simp

theorem represent {u : 𝓢'(E,ℂ)} {C : ℝ} (p : 0 ≤ C)
    (b : ∀ φ : 𝓢(E,ℂ), ‖u φ‖ ≤ C * ‖φ.toLp 2 μ‖) :
    ∃ g : Lp ℂ 2 μ, ‖g‖ ≤ C ∧ u = (g : 𝓢'(E,ℂ)) := by
  let e := (SchwartzMap.toLpCLM ℂ ℂ 2 μ).toLinearMap
  let l : 𝓢(E,ℂ) →ₗ[ℂ] ℂ := ⟨⟨u,map_add u⟩,map_smul u⟩
  have d : DenseRange e := SchwartzMap.denseRange_toLpCLM (p := 2) (by simp)
  have a : ∀ φ, ‖l φ‖ ≤ C * ‖e φ‖ := b
  let L := l.extendOfNorm e
  have n : ‖L‖ ≤ C := L.opNorm_le_bound p (LinearMap.norm_extendOfNorm_apply_le d C a)
  refine ⟨star ((InnerProductSpace.toDual ℂ _).symm L),by rw [star_norm]; simpa using n,?_⟩
  ext φ
  rw [lp_pair,star_star,InnerProductSpace.toDual_symm_apply]
  exact (LinearMap.extendOfNorm_eq (f := l) d ⟨C,a⟩ φ).symm


/-- Closedness under distributional limits, with no loss in the bound. -/
theorem limit_bound {ι : Type*} {l : Filter ι} [l.NeBot]
    {u : 𝓢'(E,ℂ)} {v : ι → Lp ℂ 2 μ} {C : ℝ} (p : 0 ≤ C)
    (b : ∀ᶠ i in l, ‖v i‖ ≤ C)
    (a : ∀ φ : 𝓢(E,ℂ), Filter.Tendsto (fun i => (v i : 𝓢'(E,ℂ)) φ) l (nhds (u φ))) :
    ∃ g : Lp ℂ 2 μ, ‖g‖ ≤ C ∧ u = (g : 𝓢'(E,ℂ)) := by
  apply represent p
  intro φ
  apply le_of_tendsto (a φ).norm
  filter_upwards [b] with i h
  rw [lp_pair]
  exact (norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right ((star_norm _).le.trans h) (norm_nonneg _))

/-- The order may be fractional. Convergence of the unweighted distributions suffices. -/
theorem sobolev_limit {ι : Type*} {l : Filter ι} [l.NeBot]
    {u : 𝓢'(E,ℂ)} {w : ι → 𝓢'(E,ℂ)} {s C : ℝ} (p : 0 ≤ C)
    (b : ∀ i, ∃ v : Lp ℂ 2 μ, ‖v‖ ≤ C ∧ besselPotential E ℂ s (w i) = (v : 𝓢'(E,ℂ)))
    (a : Filter.Tendsto w l (nhds u)) : MemSobolev s 2 u := by
  choose v h e using b
  have t := ((besselPotential E ℂ s).continuous.tendsto u).comp a
  obtain ⟨g,_,q⟩ := limit_bound (u := besselPotential E ℂ s u) (l := l)
    (v := v) p (Filter.Eventually.of_forall h) (by
      intro φ
      simp_rw [← e]
      exact (PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.mp t) φ)
  exact ⟨g,q⟩

end
end LiYau.Regularity
