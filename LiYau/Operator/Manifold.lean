import LiYau.Operator.Smooth

/-! # Smoothness of Hilbert-valued maps tested by pairings -/
open Set Filter Topology
open scoped ContDiff Manifold
namespace LiYau.OperatorSmooth
variable {E H X F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [I.Boundaryless]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

theorem hilbert {f : X → F} {s : Set X} (o : IsOpen s)
    (h : ∀ v, ∀ x ∈ s, ContMDiffAt I 𝓘(ℝ,ℝ) ∞ (fun z => inner ℝ v (f z)) x)
    {x : X} (i : x ∈ s) : ContMDiffAt I 𝓘(ℝ,F) ∞ f x := by
  let e := extChartAt I x
  let U := e.target ∩ e.symm ⁻¹' s
  have a : IsOpen U := by
    refine isOpen_iff_mem_nhds.mpr fun y hy => ?_
    have b := (isOpen_extChartAt_target (I:=I) x).mem_nhds hy.1
    exact inter_mem b (((continuousOn_extChartAt_symm _).continuousAt b).preimage_mem_nhds
      (o.mem_nhds hy.2))
  have j : e x ∈ U := ⟨mem_extChartAt_target _,by simpa [e] using i⟩
  let L : F ≃ₗᵢ[ℝ] StrongDual ℝ F := InnerProductSpace.toDual ℝ F
  have c : ContDiffOn ℝ ∞ (fun z => L (f (e.symm z))) U := by
    apply smooth a
    intro v z hz
    have d : ContMDiffAt 𝓘(ℝ,E) I ∞ e.symm z :=
      (contMDiffOn_extChartAt_symm _).contMDiffAt ((isOpen_extChartAt_target x).mem_nhds hz.1)
    have b := contMDiffAt_iff_contDiffAt.mp ((h v _ hz.2).comp z d)
    exact b.contDiffWithinAt.congr (fun w _ => real_inner_comm _ _) (real_inner_comm _ _)
  rw [contMDiffAt_iff_source]
  apply ContMDiffAt.contMDiffWithinAt
  rw [contMDiffAt_iff_contDiffAt]
  have r : ContDiff ℝ ∞ L.symm := LinearIsometryEquiv.contDiff _
  exact ((r.comp_contDiffOn c).congr (fun z _ => (L.symm_apply_apply _).symm)).contDiffAt
    (a.mem_nhds j)

end LiYau.OperatorSmooth
