import LiYau.VectorVolumeIntegral
import LiYau.TransportOscillation

/-! # Local oscillation in a smooth positive density chart -/
open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau.VectorForm
noncomputable section
variable {E H X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  [Fintype ι] {V : ι → Field I X} {Y : ι → Field 𝓘(ℝ,E) E}
  [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
  [FiniteDimensional ℝ E] [LocallyCompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace E] [BorelSpace E] {ν : Measure E} [ν.IsAddHaarMeasure]
  {e : OpenPartialHomeomorph X E} {U W : Set E} {f : X → ℝ} {x : X}
local notation "J" => 𝓘(ℝ,E)
set_option backward.isDefEq.respectTransparency false

variable [CompactSpace X] [Nontrivial E]

theorem SmoothDensity.local_oscillation (s : SmoothDensity I μ ν)
    (b : ∀ x, BracketRank V x) (x : X) :
    ∃ B ∈ 𝓝 x, IsCompact B ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ f : X → ℝ, CMDiff ∞ f → ∃ a : ℝ,
      (∫ y in B, |f y - a| ∂μ) ≤ C * ∫ z, horizontalNorm V f z ∂μ := by
  let _ := s.locallyFinite
  obtain ⟨e,g,i⟩ := s.volume_chart x
  obtain ⟨F,Z,h,j,d⟩ := g.fields i V
  have t := F.map_source j
  obtain ⟨r,p,l⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (F.open_target.mem_nhds t)
  let K := closedBall (F x) r
  have k : IsCompact K := isCompact_closedBall _ _
  have o : F x ∈ interior K := mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds _ p)
  have a (z) (w : z ∈ K) : BracketRank Z z := by
    simpa [F.right_inv (l w)] using h.rank d (F.map_target (l w)) (b _)
  obtain ⟨W,n,q,C,v,u⟩ := Transport.local_estimate (ν := ν) k o a
  let L := W ∩ K
  have m : L ∈ 𝓝 (F x) := inter_mem n (closedBall_mem_nhds _ p)
  have H : IsCompact L := q.inter k
  have A : L ⊆ F.target := inter_subset_right.trans l
  have R : F.symm '' L ∈ 𝓝 x := by
    apply mem_of_superset (inter_mem (F.open_source.mem_nhds j)
      ((F.continuousAt j).preimage_mem_nhds m))
    exact fun y i => ⟨F y,i.2,F.left_inv i.1⟩
  refine ⟨_,R,H.image_of_continuousOn (F.symm.continuousOn.mono A),C,v,fun f c => ?_⟩
  obtain ⟨g,y,w⟩ := h.smooth_extension d k l c
  obtain ⟨z,r⟩ := u g y
  refine ⟨z,?_⟩
  rw [h.integral_back (f := fun y => |f y - z|) H A ((c.continuous.sub continuous_const).abs)]
  have e : (∫ x in L, |f (F.symm x) - z| ∂ν) = ∫ x in L, |g x - z| ∂ν := by
    apply setIntegral_congr_fun H.measurableSet
    exact fun a i => by rw [(w a i.2).1]
  have i : (∫ x in K, horizontalNorm Z g x ∂ν) =
      ∫ x in F.symm '' K, horizontalNorm V f x ∂μ := by
    rw [h.integral_back k l (horizontalNorm_continuous V c)]
    exact setIntegral_congr_fun k.measurableSet fun a i => (w a i).2
  rw [i] at r
  rw [e]
  refine le_trans (setIntegral_mono_set
    ((y.continuous.sub continuous_const).abs.continuousOn.integrableOn_compact q)
      (ae_of_all _ fun _ => abs_nonneg _) (Eventually.of_forall inter_subset_left)) (r.trans ?_)
  exact mul_le_mul_of_nonneg_left (setIntegral_le_integral
    ((horizontalNorm_continuous V c).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (ae_of_all _ fun _ => Real.sqrt_nonneg _)) v

end
end LiYau.VectorForm
