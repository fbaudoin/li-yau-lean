import LiYau.SymbolUpper
import LiYau.VectorBump

/-! # A local zero contact bound along subunit paths -/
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


/-- Restrict a symbol by a smooth nonnegative weight. -/
def weightedSymbol (c : CMDiff ∞ f) (p : ∀ x, 0 ≤ f x) : DiffusionSymbol I X where
  map x := f x • A.map x
  symm x ξ η := by simp only [smul_apply,map_smul,A.symm x ξ η]
  nonneg x ξ := by
    simp only [smul_apply,map_smul,smul_eq_mul]
    exact mul_nonneg (p x) (A.nonneg x ξ)
  smooth g d := c.smul_section (A.smooth g d)

variable {A} [I.Boundaryless] [FiniteDimensional ℝ E] [LocallyCompactSpace X]
  [SecondCountableTopology X] {γ : ℝ → X} {σ : ℝ → ℝ} {u : ℝ}

open LiYau.Envelope

/-- A continuous function with zero horizontal derivative in the
upper-test sense cannot decrease along short segments of a subunit path. -/
theorem ACPath.local_zero (h : A.ACPath γ σ 0 1) (hu : u ∈ Ico (0:ℝ) 1)
    (q : Continuous f) (p : ∀ᶠ x in 𝓝 (γ u), ∀ r : ℝ, 0 < r →
      ∀ g : X → ℝ, CMDiff ∞ g → IsLocalMax ((fun y => r*f y)-g) x → A.pair g g x = 0) :
    ∀ᶠ w in 𝓝[>] u, f (γ u) ≤ f (γ w) := by
  obtain ⟨U,l,o,x⟩ := _root_.mem_nhds_iff.mp p
  obtain ⟨χ,dχ,_,b,mχ,one⟩ := bump I (isCompact_singleton (x:=γ u)) o (singleton_subset_iff.mpr x)
  let D := A.weightedSymbol dχ (fun y => (mχ y).1)
  have contact (r : ℝ) (hr : 0 < r) : D.Contact (fun y => r*f y) := by
    intro z g c j
    have H : D.pair g g z = χ z * A.pair g g z := by
      change mvfderiv I g z (χ z • A.map z (mvfderiv I g z)) = _
      rw [map_smul,smul_eq_mul,pair]
    rw [H]
    by_cases hz : z ∈ U
    · rw [l hz r hr g c j,mul_zero]
      exact zero_le_one
    rw [image_eq_zero_of_notMem_tsupport (fun i => hz (b i)),zero_mul]
    exact zero_le_one
  obtain ⟨φ,K,L,c,k,m,i,l⟩ := D.coord_patch (γ u) toEuclidean
  obtain ⟨T,t,v,s⟩ := exists_compact_subset isOpen_interior m
  have d : ∀ᶠ z in 𝓝 u, z ∈ Icc (0:ℝ) 1 → γ z ∈ T ∧ χ (γ z) = 1 :=
    eventually_nhdsWithin_iff.mp
      (h.continuous u (Ico_subset_Icc_self hu) (inter_mem (mem_interior_iff_mem_nhds.mp v) (one _ (mem_singleton _))) )
  obtain ⟨δ,pδ,g⟩ := Metric.mem_nhds_iff.mp d
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds u pδ),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hu.2)] with w hw ow ew
  have a : u < w := hw
  have J : Icc u w ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc hu.1 ew.le
  have B : ∀ z ∈ Icc u w, γ z ∈ T ∧ χ (γ z) = 1 := by
    intro z hz
    refine g (Metric.mem_ball.mpr ?_) (J hz)
    rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hz.1)]
    exact lt_of_le_of_lt (sub_le_sub_right hz.2 _) ((le_abs_self _).trans_lt
      (by simpa [mem_ball,Real.dist_eq] using ow : |w-u| < δ))
  have r := h.restrict a.le J

  have R : D.ACPath γ σ u w := by
    refine ⟨r.ordered,r.continuous,r.ac,r.integrable,?_⟩
    filter_upwards [r.speed] with t ht ht'
    obtain ⟨v,e,j⟩ := ht ht'
    refine ⟨v,e,?_⟩
    intro ξ i
    apply j
    change ξ (χ (γ t) • A.map (γ t) ξ) ≤ 1 at i
    rwa [(B t ht').2,one_smul] at i
  by_contra! L₀
  let V := ∫ t in u..w, σ t
  let z := (|V|+1)/(f (γ u)-f (γ w))
  have Z : 0 < z := div_pos (by positivity) (sub_pos.mpr L₀)
  have y := R.chart c k ⟨_,interior_subset m⟩ t s i l (fun x hx => (B x hx).1)
    (continuous_const.mul q) (contact z Z)
  have E : z*(f (γ u)-f (γ w)) = |V|+1 := div_mul_cancel₀ _ (sub_pos.mpr L₀).ne'
  change z*f (γ u) - z*f (γ w) ≤ V at y
  linarith only [y,E,le_abs_self V]
end DiffusionSymbol
end
end LiYau
