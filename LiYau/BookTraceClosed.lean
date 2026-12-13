import LiYau.BookTraceEstimate

/-! # Closedness of the trace identity under simultaneous L² limits -/
open Set Filter Topology MeasureTheory Metric Real
open scoped ENNReal NNReal
namespace LiYau.Book
noncomputable section
variable {N d : ℕ} {r s t v D A δ : ℝ} {same : Bool}
open WithLp
variable {u v w : Flat d}
variable {i j : Fin N}
variable {x y : Point N d}
variable {f g : Point N d → ℝ} {K L : ℝ≥0}
open scoped ContDiff
variable {G : Point N d → Flat d} {F φ : Flat d → ℝ} {D₀ : Flat d → Flat d}
local notation "τ" => (volume : Measure (Flat d))
local notation "σ" => (volume : Measure (Base d))
variable {T : Base d → ℝ}

private theorem scalar_test {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : Continuous φ) (k : HasCompactSupport φ) (v : E) :
    MemLp (fun u => φ u • v) 2 (half d) :=
  (c.smul continuous_const).memLp_of_hasCompactSupport k.smul_right

theorem HasTrace.closed {a : ℕ → Lp ℝ 2 (half d)} {b : ℕ → Lp (Flat d) 2 (half d)}
    {t : ℕ → Lp ℝ 2 σ} {x : Lp ℝ 2 (half d)} {y : Lp (Flat d) 2 (half d)} {z : Lp ℝ 2 σ}
    (h : ∀ n, HasTrace (a n) (b n) (t n))
    (p : Tendsto a atTop (𝓝 x)) (q : Tendsto b atTop (𝓝 y)) (r : Tendsto t atTop (𝓝 z)) :
    HasTrace x y z := by
  refine ⟨Lp.memLp _,Lp.memLp _,Lp.memLp _,fun φ c k v => ?_⟩
  have g : MemLp (fun u => φ u • v) 2 (half d) :=
    scalar_test c.continuous k v
  have l := test_mem c k (-v)
  have m := edge_test c k
  have e (w : Lp (Flat d) 2 (half d)) : inner ℝ w (g.toLp _) =
      ∫ u, φ u * inner ℝ (w u) v ∂half d := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [g.coeFn_toLp] with x a
    rw [a,real_inner_smul_right]
  have i (w : Lp ℝ 2 (half d)) : inner ℝ w (l.toLp _) =
      ∫ u, fderiv ℝ φ u (-v) * w u ∂half d := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [l.coeFn_toLp] with x a
    rw [a,Real.inner_apply,mul_comm]
  have j (w : Lp ℝ 2 σ) : inner ℝ w (m.toLp _) = ∫ u, φ (edge u) * w u := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [m.coeFn_toLp] with x a
    rw [a,Real.inner_apply,Function.comp_apply,mul_comm]
  rw [← e,← i,← j]
  apply tendsto_nhds_unique_of_eventuallyEq (q.inner tendsto_const_nhds)
    ((p.inner tendsto_const_nhds).sub (tendsto_const_nhds.mul (r.inner tendsto_const_nhds)))
  filter_upwards with n
  rw [e,i,j]
  exact (h n).parts _ c k _


variable [NeZero N]
theorem trace_exists (a : Space N d) :
    ∃ t : Lp ℝ 2 σ, ‖t‖ ≤ ‖a‖ ∧
      ∀ i, HasTrace (pull i (value N d a)) (pull i (slopeL N d a)) t := by
  obtain ⟨w,h,r⟩ := seq a
  have rep (n : ℕ) : ∃ f : Point N d → ℝ, Continuous f ∧
      ⇑(value N d (w n)) =ᵐ[μ N d] f := by
    obtain ⟨f,⟨K,l⟩,_,e,_⟩ := h n
    exact ⟨f,l.continuous,e⟩
  choose f c e using rep
  have u (n : ℕ) := core_page (h n) (c n) (e n)
  let t (n : ℕ) := (u n 0).trace.toLp _
  have s (n : ℕ) : ⇑(t n) =ᵐ[σ] f n ∘ spinePoint := (u n 0).trace.coeFn_toLp
  have b : CauchySeq t := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0]
    apply squeeze_zero (fun _ => dist_nonneg) _ (cauchySeq_iff_tendsto_dist_atTop_0.mp r.cauchySeq)
    exact fun n => core_dist (h n.1) (h n.2) (c _) (c _) (e _) (e _) (s _) (s _)
  obtain ⟨z,p⟩ := cauchySeq_tendsto_of_complete b
  refine ⟨z,le_of_tendsto_of_tendsto' p.norm r.norm
    (fun n => core_bound (h n) (c n) (e n) (s n)),fun i => ?_⟩
  exact HasTrace.closed (fun n => (u n i).congr EventuallyEq.rfl EventuallyEq.rfl (s n))
    ((((pull i).comp (value N d)).continuous.tendsto a).comp r)
    ((((pull i).comp (slopeL N d)).continuous.tendsto a).comp r) p

end
end LiYau.Book
