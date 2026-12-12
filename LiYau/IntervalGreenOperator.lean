import LiYau.IntervalGreenPatch

/-! # The Green operator solves the local Poisson equation on interval balls -/

open MeasureTheory Set Metric Filter Topology
namespace LiYau.Interval

variable {x : X} {s T θ M : ℝ} {f g : X → ℝ}

/-- The right hand side needs local form lifts because this is required
by the spatial solution class. No regularity of another solution is used. -/
theorem green_spatial (hT : 0 < T) (hθ : θ < 1) (h : DecayOn (ball x s) T θ)
    (m : Measurable g) (b : ∀ y ∈ ball x s, |g y| ≤ M)
    (l : ∀ V, IsOpen V → closure V ⊆ ball x s → ∃ d, Matches V d g) :
    Spatial (ball x s) (potential (ball x s) g) (fun y => -g y) := by
  let U := ball x s
  have iv := potential_memLp hT hθ h m b
  have ib : MemLp (U.indicator g) 2 volume := by
    apply MemLp.of_bound (m.indicator measurableSet_ball).aestronglyMeasurable |M|
    apply ae_of_all
    intro y
    by_cases hy : y ∈ U
    · rw [indicator_of_mem hy]
      exact (b y hy).trans (le_abs_self _)
    rw [indicator_of_notMem hy,norm_zero]
    exact abs_nonneg _
  intro V hv hs
  obtain ⟨d,hd⟩ := l V hv hs
  obtain ⟨a,p,ha,hp,h0,h1,e⟩ :=
    (potential_tested hT hθ h m b).patch iv ib isOpen_ball hv hs
  have d' : Matches V ((-1:ℝ) • d) (fun y => -g y) := by simpa using hd.smul (-1)
  refine ⟨a,_,ha,d',p,hp,h0,h1,?_⟩
  unfold Matches at d'
  filter_upwards [e,d',ae_restrict_mem hv.measurableSet] with y j k hy
  rw [k]
  rw [indicator_of_mem (hs (subset_closure hy))] at j
  exact j

/-- Step 1 of Proposition `local-poisson` for the Borel interval class.
This is the full statement of the Green operator field on balls with uniform decay. -/
theorem green_op (x : X) (s T θ : ℝ) (hT : 0 < T) (hθ : θ < 1)
    (h : ∀ w ∈ ball x s, ∫ y in ball x s, killed (ball x s) T w y ≤ θ)
    (f g : X → ℝ) (M : ℝ) (p : borelClass.Poisson (ball x s) f g)
    (b : ∀ y ∈ ball x s, |g y| ≤ M) :
    borelClass.Poisson (ball x s)
      (fun w => ∫ y in ball x s, greenKernel (ball x s) w y * g y) (fun y => -g y) := by
  refine ⟨green_spatial hT hθ h p.2.2 b ?_,potential_meas _ p.2.2,p.2.2.neg⟩
  intro V hv hs
  obtain ⟨_,d,_,hd,_⟩ := p.1 V hv hs
  exact ⟨d,hd⟩

end LiYau.Interval
