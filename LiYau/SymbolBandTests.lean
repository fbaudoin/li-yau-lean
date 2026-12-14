import LiYau.SymbolLiftCost
import LiYau.SymbolWideCollar

/-! # Tests with an integrated cost on a prescribed region -/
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

open Curvature
variable [I.Boundaryless]

variable {Z : DiffusionSymbol I X} {V J C a t ε δ : ℝ} {D U S : Set X}

/-- Overlap is tested locally. No control is required away from U. -/
def OverlapOn (A Z : DiffusionSymbol I X) (C : ℝ) (U : Set X) : Prop :=
  U ⊆ closure {x | A.OverlapAt Z C x}

/-- One cutoff for a time interval. Its cost may be large, but only
the weighted integral is needed. The majorant can depend on time. -/
def EnergyTest (A Z : DiffusionSymbol I X) (μ : Measure X) (V : ℝ)
    (D S : Set X) (w : ℝ → X → ℝ) (a t δ ε : ℝ) (σ : ℝ := 1) : Prop :=
  ∃ (g : X → ℝ) (J : X → ℝ), CMDiff ∞ g ∧ HasCompactSupport g ∧
    (∀ x, g x ^ 2 ≤ 1) ∧ (∀ x ∈ D, g x = σ) ∧ (∀ x ∉ S, g x = 0) ∧
    A.LiftControl Z g V J ∧ ∀ r ∈ Icc a t, ∃ E : X → ℝ, Integrable E μ ∧
      (∫ x, E x ∂μ) ≤ ε ∧ ∀ x, w r x * max (J x - δ) 0 ≤ E x

omit [MeasurableSpace X] [BorelSpace X] [MeasurableSpace E] [BorelSpace E] in
theorem OverlapOn.test (h : A.OverlapOn Z C U) (l : 0 ≤ C) (k : 1 ≤ J)
    (b : (V*C)^3 ≤ J) (c : CMDiff ∞ g) (f : ∀ x ∉ U, A.pair g g x = 0) :
    A.TestCost Z g V J := by
  refine ⟨k,fun x => ?_⟩
  by_cases i : x ∈ U
  · refine closure_mono ?_ (h i)
    intro y hy v p q
    exact OverlapAt.cost hy l c p k
      ((pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right q l) 3).trans b)
  exact subset_closure (fun _ _ _ => liftCost_flat (f x i))

variable {w : ℝ → X → ℝ}
omit [MeasurableSpace E] [BorelSpace E] [BorelSpace X] in
theorem CollarTests.local_test (h : A.CollarTests μ D (S \ D) C)
    (O : A.OverlapOn Z C S) (l : 1 ≤ C) (b : 0 < V) (m : V*C ≤ 1)
    (sub : D ⊆ S) (p : 0 < ε) (c : ContinuousOn w.uncurry (Icc a t ×ˢ univ)) :
    A.EnergyTest Z μ V D S w a t 1 ε (1/C) := by
  have P := zero_lt_one.trans_le l
  have C₁ : ContinuousOn (fun r x => (1/C)^2*w r x).uncurry (Icc a t ×ˢ univ) :=
    continuousOn_const.mul c
  obtain ⟨g,d,k,u,e,z,f,E,i,hE,y⟩ := h p _ C₁
  let v := (1/C) • g
  have H : CMDiff ∞ v := contMDiff_const.mul d
  have Q (x) : A.pair v v x = (1/C)^2*A.pair g g x := by
    unfold v
    rw [A.pair_scale H d,A.pair_comm _ g,A.pair_scale d d]
    ring
  have T := O.test P.le le_rfl (pow_le_one₀ (by positivity) m (n:=3)) H
    (fun x hx => by rw [Q,f x (fun H => hx H.1),mul_zero])
  refine ⟨v,_,H,k.smul_left,?_,fun x hx => by simp [v,e x hx],
    fun x hx => by simp [v,z x (fun H => hx H.1) (fun H => hx (sub H))],T.control H,?_⟩
  · intro x
    simp only [v,Pi.smul_apply,smul_eq_mul,mul_pow]
    exact (mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (by positivity) (one_div_le_one_div_of_le one_pos l |>.trans
      (by norm_num)))).trans (u x)
  intro r hr
  refine ⟨E,i,hE,fun x => ?_⟩
  rw [one_mul,Q,show (1/C)^2*A.pair g g x - 1 = (1/C)^2*(A.pair g g x-C ^ 2) by field_simp,
    show max ((1/C)^2*(A.pair g g x-C ^ 2)) 0 = (1/C)^2*max (A.pair g g x-C ^ 2) 0 by
      rw [mul_max_of_nonneg _ _ (by positivity),mul_zero]]
  linarith only [y r hr x]

omit [MeasurableSpace E] [BorelSpace E] [BorelSpace X] in
theorem CollarTests.global_test (h : A.CollarTests μ D U C)
    (O : A.OverlapOn Z C U) (l : 0 ≤ C) (k : 1 ≤ J) (b : (V*C)^3 ≤ J)
    (p : 0 < ε) (c : ContinuousOn w.uncurry (Icc a t ×ˢ univ))
    (n : ∀ r ∈ Icc a t, ∀ x, 0 ≤ w r x)
    (m : ∀ r ∈ Icc a t, Integrable (S.indicator (w r)) μ ∧
      J*C ^ 2*(∫ x, S.indicator (w r) x ∂μ) ≤ ε/2)
    (sub : U ⊆ S) : A.EnergyTest Z μ V D univ w a t 0 ε := by
  have C₁ : ContinuousOn (fun r x => J*w r x).uncurry (Icc a t ×ˢ univ) :=
    continuousOn_const.mul c
  obtain ⟨g,d,tg,u,e,_,f,E,i,hE,y⟩ := h (half_pos p) _ C₁
  refine ⟨g,_,d,tg,u,e,by simp,(O.test l k b d f).control d,?_⟩
  intro r hr
  obtain ⟨I,Q⟩ := m r hr
  refine ⟨_,i.add (I.const_mul (J*C ^ 2)),?_,?_⟩
  · erw [integral_add i (I.const_mul _),integral_const_mul]
    linarith only [hE,Q]
  intro x
  have N := n r hr x
  have K := zero_le_one.trans k
  have T := y r hr x
  have P := A.pair_nonneg g x
  simp only [Pi.add_apply,sub_zero,max_eq_left (mul_nonneg K P)]
  by_cases hx : x ∈ S
  · rw [indicator_of_mem hx]
    linarith only [T,mul_le_mul_of_nonneg_left (le_max_left (A.pair g g x - C ^ 2) 0)
      (mul_nonneg K N)]
  rw [indicator_of_notMem hx,f x (fun H => hx (sub H))]
  rw [f x (fun H => hx (sub H))] at T
  simpa [max_eq_right (neg_nonpos.mpr (sq_nonneg C))] using T

end DiffusionSymbol
end
end LiYau
