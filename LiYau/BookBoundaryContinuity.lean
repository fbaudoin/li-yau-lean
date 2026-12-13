import LiYau.BookPageExtension

/-! # Continuous dependence of the half-space trace on the Sobolev pair -/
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
namespace Boundary
variable {a b : U d} {p q : P d} {z y : Z d}

theorem difference (h : HasTrace a p z) (m : HasTrace b q y) :
    HasTrace (⇑(a-b)) (⇑(p-q)) (⇑(z-y)) := by
  apply trace_iff.mpr
  intro u w t l v
  simp only [map_sub,inner_sub_left]
  linear_combination trace_iff.mp h u w t l v - trace_iff.mp m u w t l v

theorem bound (h : HasTrace a p z) : ‖z‖^2 ≤ ‖a‖^2 + ‖p‖^2 := by
  have e := h.sobolev.boundary_bound
  rw [Lp.ext (h.sobolev.boundary_spec.unique h),← norm_sq_ae (a := a) EventuallyEq.rfl,
    ← norm_sq_ae (a := p) EventuallyEq.rfl] at e
  exact e

theorem trace_tendsto {ι : Type*} {l : Filter ι}
    {A : ι → U d} {B : ι → P d} {C : ι → Z d}
    (h : ∀ i, HasTrace (A i) (B i) (C i)) (m : HasTrace a p z)
    (x : Tendsto A l (𝓝 a)) (r : Tendsto B l (𝓝 p)) :
    Tendsto C l (𝓝 z) := by
  rw [tendsto_iff_norm_sub_tendsto_zero] at x r ⊢
  have e := ((x.pow 2).add (r.pow 2)).sqrt
  simp only [zero_pow (by decide : 2 ≠ 0),zero_add,sqrt_zero] at e
  exact squeeze_zero (fun _ => norm_nonneg _) (fun i =>
    le_sqrt_of_sq_le (bound (difference (h i) m))) e


open Sobolev
variable {u₀ : Lp ℝ 2 (volume : Measure (Flat d))}
  {P₀ : Lp (Flat d) 2 (volume : Measure (Flat d))}

theorem shift_graph (h : (u₀,P₀) ∈ closure (TestPairs (Flat d))) (v : Flat d) :
    (shift v u₀, shift v P₀) ∈ closure (TestPairs (Flat d)) := by
  obtain ⟨p,m,t⟩ := mem_closure_iff_seq_limit.mp h
  exact mem_closure_of_tendsto
    ((((shift v).continuous.tendsto u₀).comp t.fst_nhds).prodMk_nhds
      (((shift v).continuous.tendsto P₀).comp t.snd_nhds))
    (Eventually.of_forall fun n => test_shift (u := (p n).1) (G := (p n).2) (m n) v)

theorem shift_continuous {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup X] [NormedSpace ℝ X] (v : E) (u : Lp X 2 (volume : Measure E)) :
    Continuous (fun t : ℝ => shift (t • v) u) := by
  let T : ℝ → C(E,E) := fun t => ⟨fun x => x+t • v,by fun_prop⟩
  have ht : Continuous T := ContinuousMap.continuous_of_continuous_uncurry T
    (show Continuous (fun p : ℝ × E => p.2+p.1 • v) by fun_prop)
  have mp (t : ℝ) : MeasurePreserving (T t) volume volume :=
    measurePreserving_add_right volume _
  exact (continuous_const (y := u)).compMeasurePreservingLp ht mp (by simp)

theorem slice_continuous (h : (u₀,P₀) ∈ closure (TestPairs (Flat d))) :
    ∃ Z₀ : ℝ → Z d, Continuous Z₀ ∧ ∀ t : ℝ,
      HasTrace (topHalf d (shift (t • normal d) u₀)) (topHalf d (shift (t • normal d) P₀)) (Z₀ t) := by
  choose Z₀ m using fun t : ℝ => full_trace (graph_weak (shift_graph h (t • normal d)))
  refine ⟨Z₀,continuous_iff_continuousAt.mpr fun t => ?_,m⟩
  exact trace_tendsto m (m t)
    (((topHalf d).continuous.comp (shift_continuous (normal d) u₀)).tendsto t)
    (((topHalf d).continuous.comp (shift_continuous (normal d) P₀)).tendsto t)

end Boundary

end
end LiYau.Book
