import LiYau.BookShiftGraph

/-! # Weak limits of bounded Hilbert-space difference quotients -/
open Set Filter Topology MeasureTheory Metric Real
open scoped ENNReal NNReal ContDiff
namespace LiYau.Book.Sobolev
noncomputable section
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}

theorem weak_limit {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] {z : ℝ → X} {M : ℝ} (b : ∀ᶠ t in 𝓝[≠] (0:ℝ), ‖z t‖ ≤ M) :
    ∃ x : X, ‖x‖ ≤ M ∧ ∀ y : X, Tendsto (fun t => inner ℝ (z t) y)
      (Ultrafilter.of (𝓝[≠] (0:ℝ)) : Filter ℝ) (𝓝 (inner ℝ x y)) := by
  let L := Ultrafilter.of (𝓝[≠] (0:ℝ))
  let p (t : ℝ) := StrongDual.toWeakDual (InnerProductSpace.toDual ℝ X (z t))
  have a : Filter.map p (L : Filter ℝ) ≤
      𝓟 (WeakDual.toStrongDual ⁻¹' closedBall (0 : StrongDual ℝ X) M) := by
    rw [le_principal_iff,mem_map]
    apply Ultrafilter.of_le
    filter_upwards [b] with t h
    change InnerProductSpace.toDual ℝ X (z t) ∈ closedBall (0 : StrongDual ℝ X) M
    simpa [mem_closedBall]
  rw [← Ultrafilter.coe_map] at a
  obtain ⟨q,m,r⟩ := (WeakDual.isCompact_closedBall _ _).ultrafilter_le_nhds _ a
  rw [Ultrafilter.coe_map] at r
  let x := (InnerProductSpace.toDual ℝ X).symm (WeakDual.toStrongDual q)
  have e : InnerProductSpace.toDual ℝ X x = WeakDual.toStrongDual q :=
    LinearIsometryEquiv.apply_symm_apply _ _
  refine ⟨x,?_,fun y => ?_⟩
  · rw [← (InnerProductSpace.toDual ℝ X).norm_map,e]
    simpa [mem_closedBall] using (show WeakDual.toStrongDual q ∈ closedBall (0 : StrongDual ℝ X) M from m)
  rw [← InnerProductSpace.toDual_apply_apply,e]
  exact ((WeakDual.continuous_eval continuous_id y).tendsto q).comp
    (show Tendsto p (L : Filter ℝ) (𝓝 q) from r)

end
end LiYau.Book.Sobolev
