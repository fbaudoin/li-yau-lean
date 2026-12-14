import LiYau.SymbolBandTests

/-! # Cutoffs with small lift costs -/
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

/-- First-order cutoffs. The two lifts need only exist for one differential
at a time, on a dense set that can depend on the cutoff. -/
def LiftTests (Z : DiffusionSymbol I X) : Prop :=
  ∀ ⦃D : Set X⦄, IsCompact D → ∀ ⦃ε : ℝ⦄, 0 < ε →
    ∃ g : X → ℝ, CMDiff ∞ g ∧ HasCompactSupport g ∧ (∀ x, g x ^ 2 ≤ 1) ∧
      (∀ x ∈ D, g x = 1) ∧ Dense {x | A.LiftCost Z g x 1 ε}

variable {A} {Z : DiffusionSymbol I X} {D : Set X} {a t V B ε : ℝ}

theorem LiftCost.lower (h : A.LiftCost Z g x 1 ε) {v : ℝ} (p : 0 < v) (q : v ≤ 1) :
    A.LiftCost Z g x v ε := by
  obtain ⟨e,w,y,j,k,u,l,m,r,b,d⟩ := h
  simp only [one_pow,one_mul] at r b d
  exact ⟨e,w,y,j,k,u,l,m,(mul_le_of_le_one_left (Z.pair_nonneg _ _) q).trans r,
    (mul_le_of_le_one_left (A.pair_nonneg _ _) (pow_le_one₀ p.le q)).trans b,
    (mul_le_of_le_one_left (Z.pair_nonneg _ _) (pow_le_one₀ p.le q)).trans d⟩

theorem LiftTests.control (h : A.LiftTests Z) (k : IsCompact D) (p : 0 < ε) (q : V ≤ 1) :
    ∃ g : X → ℝ, CMDiff ∞ g ∧ HasCompactSupport g ∧ (∀ x, g x ^ 2 ≤ 1) ∧
      (∀ x ∈ D, g x = 1) ∧ A.LiftControl Z g V (fun _ => ε) := by
  obtain ⟨g,d,l,w,u,m⟩ := h k p
  refine ⟨g,d,l,w,u,continuous_const,?_,m.mono (fun x hx _ i b => LiftCost.lower hx i (b.trans q))⟩
  exact fun x => closure_minimal (s:={x | A.LiftCost Z g x 1 ε}) (fun y hy => hy.1)
    (isClosed_le (A.pair_reg d d).continuous continuous_const) (m x)

variable [MeasurableSpace X] {μ : Measure X} {w : ℝ → X → ℝ}

theorem LiftTests.unit_test (h : A.LiftTests Z) (k : IsCompact D) (q : V ≤ 1) :
    A.EnergyTest Z μ V D univ w a t 1 0 := by
  obtain ⟨g,d,l,u,e,c⟩ := h.control k one_pos q
  exact ⟨g,_,d,l,u,e,by simp,c,fun _ _ => ⟨0,integrable_zero _ _ _,by simp,by simp⟩⟩

theorem LiftTests.small_test (h : A.LiftTests Z) (k : IsCompact D) (p : 0 < ε) (q : V ≤ 1)
    (b : ∀ r ∈ Icc a t, Integrable (w r) μ ∧ (∫ x, w r x ∂μ) ≤ B) :
    A.EnergyTest Z μ V D univ w a t 0 ε := by
  have P : 0 < ε/(|B|+1) := by positivity
  obtain ⟨g,d,l,u,e,c⟩ := h.control k P q
  refine ⟨g,_,d,l,u,e,by simp,c,?_⟩
  intro r hr
  obtain ⟨i,m⟩ := b r hr
  refine ⟨_,i.const_mul (ε/(|B|+1)),?_,fun x => ?_⟩
  · rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (m.trans ((le_abs_self _).trans
      (le_add_of_nonneg_right zero_le_one))) P.le).trans (div_mul_cancel₀ _ (by positivity)).le
  simp only [sub_zero,max_eq_left P.le,mul_comm,le_refl]
end DiffusionSymbol
end
end LiYau
