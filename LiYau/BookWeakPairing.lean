import LiYau.BookWeakCluster

/-! # An L² pairing test for weak gradients -/
open Set Filter Topology MeasureTheory Metric Real
open scoped ENNReal NNReal ContDiff
namespace LiYau.Book.Sobolev
noncomputable section
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}

local notation "ν" => (volume : Measure E)
variable {u : Lp ℝ 2 (volume : Measure E)} {G : Lp E 2 (volume : Measure E)}

variable {φ : E → ℝ} {a : Lp ℝ 2 (volume : Measure E)}
  {b : Lp E 2 (volume : Measure E)}

theorem weak_pairing (c : ContDiff ℝ ∞ φ) (k : HasCompactSupport φ) (v : E) :
    ∃ (x : Lp E 2 ν) (y : Lp ℝ 2 ν), ∀ (u : Lp ℝ 2 ν) (G : Lp E 2 ν),
      (inner ℝ G x = ∫ z, φ z * inner ℝ (G z) v) ∧
      (inner ℝ u y = ∫ z, fderiv ℝ φ z (-v) * u z) := by
  have p : MemLp (fun z => φ z • v) 2 volume :=
    (c.continuous.smul continuous_const).memLp_of_hasCompactSupport k.smul_right
  have q : MemLp (fun z => fderiv ℝ φ z (-v)) 2 volume := by
    apply ((c.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
    apply HasCompactSupport.of_support_subset_isCompact k.isCompact
    intro z h
    by_contra e
    exact h (by simp [fderiv_of_notMem_tsupport ℝ e])
  refine ⟨p.toLp _,q.toLp _,fun u G => ⟨?_,?_⟩⟩
  · rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [p.coeFn_toLp] with z h
    rw [h,real_inner_smul_right]
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [q.coeFn_toLp] with z h
  rw [h,Real.inner_apply,mul_comm]

theorem test_weak (h : (u,G) ∈ TestPairs E) : WeakGradient (⇑u) (⇑G) := by
  obtain ⟨F,c,k,(a : ⇑u =ᵐ[ν] F),(b : ⇑G =ᵐ[ν] gradient F)⟩ := h
  obtain ⟨K,l⟩ := c.lipschitzWith_of_hasCompactSupport k (by simp)
  intro φ p q v
  obtain ⟨L,m⟩ := p.lipschitzWith_of_hasCompactSupport q (by simp)
  refine Eq.trans ?_ ((l.integral_lineDeriv_mul_eq (μ := volume) m q v).trans ?_)
  · apply integral_congr_ae
    filter_upwards [b] with x e
    rw [e,grad_line (c.differentiable (by simp) x),mul_comm]
  apply integral_congr_ae
  filter_upwards [a] with x e
  rw [e,(p.differentiable (by simp) x).lineDeriv_eq_fderiv]

theorem graph_weak (h : (u,G) ∈ closure (TestPairs E)) : WeakGradient (⇑u) (⇑G) := by
  obtain ⟨p,m,t⟩ := mem_closure_iff_seq_limit.mp h
  intro φ c k v
  obtain ⟨x,y,e⟩ := weak_pairing c k v
  rw [← (e u G).1,← (e u G).2]
  apply tendsto_nhds_unique_of_eventuallyEq (t.snd_nhds.inner tendsto_const_nhds)
    (t.fst_nhds.inner tendsto_const_nhds)
  filter_upwards with n
  exact ((e (p n).1 (p n).2).1.trans
    (test_weak (u := (p n).1) (G := (p n).2) (m n) φ c k v)).trans (e (p n).1 (p n).2).2.symm


variable {g : Lp ℝ 2 (volume : Measure E)}

theorem EnergyEquation.second (q : EnergyEquation G g)
    (h : (u,G) ∈ closure (TestPairs E)) (v : E) :
    ∃ B : Lp E 2 ν, ‖B‖ ≤ ‖g‖ * ‖v‖ ∧ WeakGradient (⇑(component v G)) (⇑B) := by
  let Z (t : ℝ) := t⁻¹ • (shift (t • v) G - G)
  have a : ∀ᶠ t in 𝓝[≠] (0:ℝ), ‖Z t‖ ≤ ‖g‖ * ‖v‖ := by
    filter_upwards [self_mem_nhdsWithin] with t e
    have r : 0 < ‖t‖ := norm_pos_iff.mpr e
    rw [show Z t = _ from rfl,norm_smul,norm_inv,inv_mul_le_iff₀ r]
    apply (q.bound h _).trans
    rw [norm_smul]
    exact le_of_eq (by ring)
  obtain ⟨B,m,p⟩ := weak_limit a
  refine ⟨B,m,fun φ c k w => ?_⟩
  obtain ⟨x,y,e⟩ := weak_pairing c k w
  rw [← (e (component v G) B).1,← (e (component v G) B).2]
  have s : Tendsto (fun t : ℝ => t⁻¹ • (shift (t • v) u - u)) (𝓝[≠] (0:ℝ))
      (𝓝 (component v G)) := by
    have j := hasDerivAt_iff_tendsto_slope.mp (shift_deriv h v 0)
    simp only [zero_smul,shift_zero] at j
    apply j.congr
    intro t
    simp [slope_def_module]
  apply tendsto_nhds_unique_of_eventuallyEq (p x)
    ((s.mono_left (Ultrafilter.of_le _)).inner tendsto_const_nhds)
  filter_upwards with t
  have b := graph_weak (graph_difference h (t • v)) φ c k w
  dsimp only [Z]
  rw [real_inner_smul_left,real_inner_smul_left,(e u _).1,(e _ G).2,b]

end
end LiYau.Book.Sobolev
