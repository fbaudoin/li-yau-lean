import LiYau.IIKernel
import LiYau.FormCaloric
import LiYau.IntervalCompatibility
import LiYau.IntervalPartII

/-! # Why Poisson extensions must respect measurability

A geodesic embeds the unit interval. Pulling back an arbitrary extension
shows why global Borel measurability conflicts with unrestricted local data.
The last example checks the default scope on a nontrivial space.
-/
open MeasureTheory Set
namespace LiYau.PoissonScope

-- A constant-speed segment between distinct points embeds the interval.
theorem nonBorel {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [GeodesicSpace X] [Nontrivial X] : ∃ f : X → ℝ, ¬ Measurable f := by
  obtain ⟨x,y,hxy⟩ := exists_pair_ne X
  have hD := dist_pos.mpr hxy
  obtain ⟨γ,h0,h1,hγ⟩ := GeodesicSpace.exists_curve x y
  have hc : Continuous γ := by
    refine (LipschitzWith.of_dist_le_mul (K := (dist x y).toNNReal) fun a b => ?_).continuous
    rw [Real.coe_toNNReal _ hD.le, Real.dist_eq]
    exact hγ a b
  let e : unitInterval → X := fun s => γ s
  have he (s : unitInterval) : dist x (e s) = dist x y * (s:ℝ) := by
    have a := hγ s 0
    have b := hγ 1 s
    rw [h0, sub_zero, abs_of_nonneg s.property.1, dist_comm] at a
    rw [h1, abs_of_nonneg (sub_nonneg.mpr s.property.2), dist_comm] at b
    change dist x (γ s) = _
    linarith [dist_triangle x (γ s) y]
  have hi : Function.Injective e := by
    intro s t H
    apply Subtype.ext
    apply mul_left_cancel₀ hD.ne'
    rw [← he, ← he, H]
  obtain ⟨f,hf⟩ := LiYau.Interval.exists_nonborel
  refine ⟨Function.extend e f 0, fun h => hf ?_⟩
  have hm : Measurable e := (hc.comp continuous_subtypeVal).measurable
  simpa only [Function.extend_comp hi] using h.comp hm

theorem noUnrestricted {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [GeodesicSpace X] [Nontrivial X] (G : IIKernel X .unrestricted) : False := by
  obtain ⟨f,hf⟩ := nonBorel (X := X)
  have h := G.Poisson_ae ∅ _ f _ isOpen_empty (G.Poisson_const ∅ isOpen_empty 0)
    (ae_of_all _ fun _ hx => False.elim hx)
  exact hf (G.Poisson_meas _ _ _ h).1

theorem noLinkAcceptsRegular {X F : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [GeodesicSpace X] [Nontrivial X] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (G : LinkKernel X) (D : FormData G.μ F) : ¬ D.AcceptsRegular G.S := by
  intro h
  obtain ⟨f,hf⟩ := nonBorel (X := X)
  have he : D.RegularOn ∅ ∅ (fun _ => f) (fun _ => f) := by
    refine ⟨⟨by simp,?_⟩,⟨fun _ _ => f,rfl,rfl,by simp⟩,?_⟩
    · intro J _ _ hj V _ _ _
      have e := eq_empty_of_subset_empty hj
      subst J
      refine ⟨fun _ => 0,⟨MemLp.zero,by simp⟩,?_⟩
      intro ζ _ _ φ _
      simp
    · intro χ L _ _ _
      exact ⟨fun _ => 0,contDiffOn_const,by simp⟩
  have hs := h isOpen_empty isOpen_empty he ∅ (empty_subset _)
  have hp := G.S.slice hs 0 ∅ isOpen_empty (by simp)
  exact hf (G.Poisson_meas _ _ _ hp).1


noncomputable example : IICKernel LiYau.Interval.X := LiYau.Interval.partIICKernel

end LiYau.PoissonScope
