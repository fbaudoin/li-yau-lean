import LiYau.SymbolNoEscape

/-! # The horizontal symbol is nonzero at every point -/
open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau
noncomputable section
open VectorForm
variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
set_option backward.isDefEq.respectTransparency false
namespace DiffusionSymbol
variable {f g : X → ℝ} {x : X} (A : DiffusionSymbol I X)
variable {y : X} {γ : ℝ → X} {σ : ℝ → ℝ} {a b u w t r : ℝ}

variable {A}

open LiYau.Envelope
variable [I.Boundaryless] [FiniteDimensional ℝ E] [LocallyCompactSpace X]
  [SecondCountableTopology X]

set_option maxHeartbeats 600000 in
/-- At a zero of a smooth nonnegative symbol the squared coordinate
distance has energy at most a constant times its own square. -/
theorem zero_patch (z : ∀ f : X → ℝ, CMDiff ∞ f → A.pair f f x ≤ 0) :
    ∃ (f : X → ℝ) (K : Set X) (B : ℝ), CMDiff ∞ f ∧ (∀ y, 0 ≤ f y) ∧ f x = 0 ∧
      K ∈ 𝓝 x ∧ 0 < B ∧ (∀ y ∈ K, A.pair f f y ≤ B^2 * f y^2) ∧
      ∀ y ∈ K, f y = 0 → y = x := by
  obtain ⟨φ,K,L,c,k,m,i,l⟩ := A.coord_patch x toEuclidean
  have ix := interior_subset m
  refine ⟨fun y => cost φ y x,K,2*|L|+1,cost_smooth c _,fun _ => sq_nonneg _,by simp [cost],
    mem_interior_iff_mem_nhds.mp m,by positivity,?_,?_⟩
  · intro y hy
    let v := φ y - φ x
    have H := l y hy x ix v
    have U : A.coordForm φ x v v = 0 := by
      apply le_antisymm _ (A.coord_nonneg _ _ _)
      change probe (I:=I) φ x v (A.map x (probe (I:=I) φ x v)) ≤ _
      rw [probe_eq c]
      exact z _ ((innerSL ℝ v).contMDiff.comp c)
    rw [U,Real.sqrt_zero,zero_add] at H
    have V := pow_le_pow_left₀ (Real.sqrt_nonneg _) H 2
    rw [Real.sq_sqrt (A.coord_nonneg _ _ _)] at V
    rw [A.energy_cost c]
    change 4*A.coordForm φ y v v ≤ (2*|L|+1)^2 * (‖v‖^2)^2
    have D : 4*L^2 ≤ (2*|L|+1)^2 := by nlinarith [sq_abs L,abs_nonneg L]
    change A.coordForm φ y v v ≤ (L*‖v‖*‖v‖)^2 at V
    linarith only [V,mul_le_mul_of_nonneg_right D (sq_nonneg (‖v‖^2))]
  intro y hy e
  apply i hy ix
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp e))

theorem SubunitDistance.active [Nontrivial X] (d : A.SubunitDistance) (x : X) :
    ∃ f : X → ℝ, CMDiff ∞ f ∧ 0 < A.pair f f x := by
  by_contra! h
  obtain ⟨f,K,B,c,q,e,k,p,l,v⟩ := zero_patch h
  obtain ⟨y,hy⟩ := exists_ne x
  obtain ⟨_,⟨γ,σ,H,a,b,_⟩,_⟩ := (d x y).exists_between (lt_add_one _)
  let S := γ ⁻¹' {x}
  have C : IsClosed (S ∩ Icc (0:ℝ) 1) := by
    rw [inter_comm]
    exact H.continuous.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  suffices Icc (0:ℝ) 1 ⊆ S from hy (b.symm.trans (this (right_mem_Icc.mpr zero_le_one)))
  apply C.Icc_subset_of_forall_mem_nhdsWithin a
  rintro u ⟨hu,ju⟩
  change γ u = x at hu
  have t : ∀ᶠ z in 𝓝 u, z ∈ Icc (0:ℝ) 1 → γ z ∈ K :=
    eventually_nhdsWithin_iff.mp (H.continuous u (Ico_subset_Icc_self ju) (hu.symm ▸ k))
  obtain ⟨δ,pδ,g⟩ := Metric.mem_nhds_iff.mp t
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds u pδ),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ju.2)] with w hw ow ew
  have r : u < w := hw
  have J : Icc u w ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc ju.1 ew.le
  have G : MapsTo γ (Icc u w) K := by
    intro z hz
    refine g (Metric.mem_ball.mpr ?_) (J hz)
    rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hz.1)]
    exact lt_of_le_of_lt (sub_le_sub_right hz.2 _) ((le_abs_self _).trans_lt
      (by simpa [mem_ball,Real.dist_eq] using ow : |w-u| < δ))
  exact v _ (G (right_mem_Icc.mpr r.le)) ((H.restrict r.le J).no_escape c q
    (by rw [hu,e]) p (fun z hz => l _ (G hz)))
end DiffusionSymbol
end
end LiYau
