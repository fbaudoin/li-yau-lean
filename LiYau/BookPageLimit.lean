import LiYau.BookTraceJoin

/-! # Recovering convergence in the closed form graph from pagewise L² limits -/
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

theorem page_norm {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (a : Lp E 2 (μ N d)) :
    ‖a‖^2 = ∑ i, ‖pull i a‖^2 := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def,pages_integral (L2.integrable_inner a a)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [pull_ae i a] with x e
  rw [e]; rfl

theorem page_cauchy {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {a : ℕ → Lp E 2 (μ N d)}
    (h : ∀ i, CauchySeq (fun n => pull i (a n))) : CauchySeq a := by
  apply cauchySeq_iff_tendsto_dist_atTop_0.mpr
  have t : Tendsto (fun n : ℕ × ℕ => ∑ i, dist (pull i (a n.1)) (pull i (a n.2)) ^ 2)
      atTop (𝓝 (∑ _ : Fin N, (0:ℝ)^2)) :=
    tendsto_finsetSum _ fun i _ => (cauchySeq_iff_tendsto_dist_atTop_0.mp (h i)).pow 2
  simp only [dist_eq_norm,← map_sub,← page_norm,zero_pow (by decide : 2 ≠ 0),Finset.sum_const_zero] at t
  simpa only [dist_eq_norm,sqrt_sq (norm_nonneg _),sqrt_zero] using t.sqrt

theorem page_limit {a : ℕ → Space N d}
    {p : Fin N → Lp ℝ 2 (half d)} {q : Fin N → Lp (Flat d) 2 (half d)}
    (h : ∀ i, Tendsto (fun n => pull i (value N d (a n))) atTop (𝓝 (p i)))
    (k : ∀ i, Tendsto (fun n => pull i (slopeL N d (a n))) atTop (𝓝 (q i))) :
    ∃ b : Space N d, ∀ i, pull i (value N d b) = p i ∧ pull i (slopeL N d b) = q i := by
  have l := page_cauchy (a := fun n => value N d (a n)) (fun i => (h i).cauchySeq)
  have m := page_cauchy (a := fun n => slopeL N d (a n)) (fun i => (k i).cauchySeq)
  obtain ⟨x,u⟩ := cauchySeq_tendsto_of_complete l
  obtain ⟨y,v⟩ := cauchySeq_tendsto_of_complete m
  have t : Tendsto (fun n => (a n).val) atTop (𝓝 (toLp 2 (x,y))) :=
    ((prod_continuous_toLp 2 (H N d) (V N d)).tendsto _).comp (u.prodMk_nhds v)
  have r := (core N d).isClosed_topologicalClosure.mem_of_tendsto t
    (Eventually.of_forall fun n => (a n).property)
  refine ⟨⟨_,r⟩,fun i => ⟨?_,?_⟩⟩
  · exact tendsto_nhds_unique (((pull i).continuous.tendsto x).comp u) (h i)
  exact tendsto_nhds_unique (((pull i).continuous.tendsto y).comp v) (k i)

end
end LiYau.Book
