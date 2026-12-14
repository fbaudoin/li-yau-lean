import LiYau.SymbolVerticalPositive

/-! # Vertical energy for signed data by smooth decomposition -/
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
variable [MeasurableSpace X] {μ : Measure X}
variable {A} [BorelSpace X]
  [FiniteDimensional ℝ E] [LocallyCompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace E] [BorelSpace E] {ν : Measure E} [ν.IsAddHaarMeasure]
  (s : SmoothDensity I μ ν)
include s
variable [I.Boundaryless] [CompleteSpace X] {p : ℝ → X → X → ℝ}
  (d : A.SubunitDistance) (q : SmoothKernel I p)
  (K : letI := s.locallyFinite; (A.dirichlet s).Kernel p)
  {b N R : ℝ}
open FormData.IsDirichlet FormData.IsDirichlet.Kernel
include K d q
variable {Z : DiffusionSymbol I X} {ρ κ ρ₁ : ℝ}
  (j : (A.calculus s Z).Commutes) (cd : (A.calculus s Z).CD (-ρ₁) ρ κ N)
  (n : 0 < N) (y : 0 < ρ) (k : 0 ≤ κ)

variable (mass : ∀ t > 0, ∀ x, (∫ y, p t x y ∂μ) = 1) (w : A.GradientBounds Z μ p)
include j cd n y k mass w
open Curvature

theorem vertical_of_bounds : Z.VerticalEnergy μ p := by
  intro f c l
  have := s.locallyFinite
  by_cases h : Nonempty X
  case neg =>
    have : IsEmpty X := not_nonempty_iff.mp h
    intro a t _ _
    exact ⟨0,fun r _ => ⟨by simp,integral_nonpos (fun x => isEmptyElim x)⟩⟩
  obtain ⟨o⟩ := h
  obtain ⟨χ,b,g,_,v,w₀⟩ := bump I (l.isCompact.insert o) isOpen_univ (subset_univ _)
  let r := f*f + χ
  have R : CMDiff ∞ r := (c.mul c).add b
  have L : HasCompactSupport r := l.mul_right.add g
  have pos (x) : 0 ≤ r x := add_nonneg (mul_self_nonneg _) (v x).1
  have O : χ o = 1 := (w₀ _ (mem_insert _ _)).self_of_nhds
  have D (x) (hx : χ x = 1) : 0 < (f+r) x := by
    change 0 < f x + (f x * f x + χ x)
    nlinarith [sq_nonneg (f x + 1/2)]
  have P (x) : 0 ≤ (f+r) x := by
    by_cases h : x ∈ tsupport f
    · exact (D _ (w₀ x (mem_insert_of_mem _ h)).self_of_nhds).le
    rw [Pi.add_apply,image_eq_zero_of_notMem_tsupport h,zero_add]
    exact pos _
  have B : 0 < r o := add_pos_of_nonneg_of_pos (mul_self_nonneg _) (by simpa only [O] using one_pos)
  have Y := vertical_positive s d q K j cd n y k mass w R L pos B
  have W := vertical_positive s d q K j cd n y k mass w (c.add R) (l.add L) P (D o O)
  intro a T i h
  obtain ⟨M,m⟩ := (W.add Y) a T i h
  refine ⟨2*M,fun t ht => ?_⟩
  have ht' := i.trans_le ht.1
  let u := evolve μ p f t
  let z := evolve μ p r t
  have U : CMDiff ∞ u := (evolve_smooth q c.continuous l).slice ht'
  have V : CMDiff ∞ z := (evolve_smooth q R.continuous L).slice ht'
  have E : evolve μ p (f+r) t = u+z := by
    funext x
    have Q : Continuous (p t x) :=
      (K.spatial _ ht').comp (continuous_const.prodMk continuous_id)
    unfold u z evolve
    simp only [Pi.add_apply,mul_add]
    exact integral_add ((Q.mul c.continuous).integrable_of_hasCompactSupport l.mul_left)
      ((Q.mul R.continuous).integrable_of_hasCompactSupport L.mul_left)
  have J (x) : Z.pair u u x ≤ 2*(Z.pair (evolve μ p (f+r) t) (evolve μ p (f+r) t) x +
      Z.pair z z x) := by
    rw [E]
    have A := Z.pair_nonneg (u+z+z) x
    rw [Z.pair_plus ((U.add V).add V) (U.add V) V,Z.pair_comm _ (u+z),
      Z.pair_comm _ z,Z.pair_plus (U.add V) (U.add V) V,Z.pair_plus V (U.add V) V,
      Z.pair_comm z (u+z)] at A
    rw [Z.pair_plus (U.add V) U V,Z.pair_comm (u+z) u,Z.pair_comm (u+z) z,
      Z.pair_plus U U V,Z.pair_plus V U V,Z.pair_comm z u] at A ⊢
    linarith
  have H := (m t ht).1.const_mul 2
  have F : Integrable (Z.pair u u) μ :=
    H.mono' (Z.pair_reg U U).continuous.aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (Z.pair_nonneg _ _)]; exact J x)
  refine ⟨F,(integral_mono F H J).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (m t ht).2 (by norm_num)

end DiffusionSymbol
end
end LiYau
