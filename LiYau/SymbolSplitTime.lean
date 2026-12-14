import LiYau.SymbolSplitCD

/-! # Integration of the weighted curvature inequality -/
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

variable {Z : DiffusionSymbol I X} {ρ κ R N T c a t B : ℝ} [IsLocallyFiniteMeasure μ]
  {u : ℝ → X → ℝ}
include s
theorem varying_time {Φ : X → ℝ} (tr : A.LiftControl Z g (c*T) Φ) (co : (A.calculus s Z).Commutes) (cd : (A.calculus s Z).CD (-R) ρ κ N)
    (n : 0 < N) (K : 0 ≤ κ) (p : 0 < c) (C : c*(2+1000*T) ≤ 2*ρ)
    (j : Smooth I (Ioi 0) u) (e : ∀ t > 0, timeD u t = A.operator s (u t))
    (d₀ : CMDiff ∞ g) (k : HasCompactSupport g)
    (w₀ : ∀ x, g x ^ 2 ≤ 1) {B₀ : ℝ}
    (e₀ : ∀ r ∈ Icc a t, ∃ E : X → ℝ, Integrable E μ ∧ (∫ x, E x ∂μ) ≤ B₀ ∧
      ∀ x, splitWeight A Z T c (u r) x * max (Φ x - 1) 0 ≤ E x)
    (i : 0 < a) (l : a < t) (w : t ≤ T)
    {S : Set X} (sub : ∀ x ∉ S, g x = 0)
    (P : ∀ r ∈ Icc a T, Integrable (S.indicator (A.pair (u r) (u r))) μ ∧
      (∫ x, S.indicator (A.pair (u r) (u r)) x ∂μ) ≤ B) :
    c*(t-a)*(∫ x, Z.pair (u t) (u t) x * ((g*g)*(g*g)) x ∂μ) ≤
      (1+1000*T+2*|R| *T+4*κ/c)*B + B₀ := by
  let G := fun (D : DiffusionSymbol I X) r => D.pair (u r) (u r)
  let H := fun D (v : X → ℝ) r => ∫ x, G D r x * v x ∂μ
  let V := fun (D : DiffusionSymbol I X) (v : X → ℝ) r =>
    ∫ x, 2 * D.pair (u r) (A.operator s (u r)) x * v x ∂μ
  have E (D : DiffusionSymbol I X) {v : X → ℝ} (d : CMDiff ∞ v) (k : HasCompactSupport v)
      (r : ℝ) (hr : 0 < r) : HasDerivAt (H D v) (V D v r) r := by
    have L : timeD (G D) r = fun x => 2 * D.pair (u r) (A.operator s (u r)) x := by
      ext x
      rw [← e r hr]
      exact (D.pair_time isOpen_Ioi j hr x).deriv
    have S := compact_time (μ:=μ) (D.pair_smooth isOpen_Ioi j) hr d.continuous k
    rw [L] at S
    exact S
  let M := 1+1000*T+2*|R| *T+4*κ/c
  let F := fun r => (r-a)*H A (g*g) r + c*(r-a)^2*H Z ((g*g)*(g*g)) r - (M*B+B₀)*(r-a)
  let D := fun r => H A (g*g) r + (r-a)*V A (g*g) r +
    2*c*(r-a)*H Z ((g*g)*(g*g)) r + c*(r-a)^2*V Z ((g*g)*(g*g)) r - (M*B+B₀)
  have L (r : ℝ) (hr : r ∈ Icc a t) : HasDerivAt F (D r) r := by
    have h := i.trans_le hr.1
    have d := (hasDerivAt_id' r).sub_const a
    have Y := ((d.mul (E A (d₀.mul d₀) k.mul_right r h)).add (((d.pow 2).const_mul c).mul
      (E Z ((d₀.mul d₀).mul (d₀.mul d₀)) k.mul_right.mul_right r h))).sub (d.const_mul ((M*B+B₀)))
    convert Y using 1
    unfold D
    simp only [Pi.pow_apply]
    ring
  have J : AntitoneOn F (Icc a t) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (f':=D) (convex_Icc _ _)
      (fun r hr => (L r hr).continuousAt.continuousWithinAt)
      (fun r hr => (L r (interior_subset hr)).hasDerivWithinAt)
    intro r hr
    rw [interior_Icc] at hr
    have U := P r ⟨hr.1.le,hr.2.le.trans w⟩
    obtain ⟨E,mE,bE,qE⟩ := e₀ r ⟨hr.1.le,hr.2.le⟩
    have Y := cost_cd s tr co cd n K p (sub_pos.mpr hr.1)
      ((sub_le_self r i.le).trans (hr.2.le.trans w)) C (j.slice (i.trans hr.1)) d₀ k w₀ mE qE sub U.1
    apply sub_nonpos.mpr
    have := (i.trans l).trans_le w
    exact Y.trans (add_le_add (mul_le_mul_of_nonneg_left U.2 (by positivity)) bE)
  have J' := J (left_mem_Icc.mpr l.le) (right_mem_Icc.mpr l.le) l.le
  have J₀ : F a = 0 := by simp [F]
  rw [J₀] at J'
  have Y : 0 ≤ H A (g*g) t := integral_nonneg fun x =>
    mul_nonneg (A.pair_nonneg _ _) (mul_self_nonneg _)
  apply le_of_mul_le_mul_left _ (sub_pos.mpr l)
  change (t-a)*(c*(t-a)*H Z ((g*g)*(g*g)) t) ≤ (t-a)*((M*B+B₀))
  unfold F at J'
  linarith only [J',mul_nonneg (sub_pos.mpr l).le Y]

theorem cost_time {Φ : X → ℝ} (tr : A.LiftControl Z g (c*T) Φ) (co : (A.calculus s Z).Commutes) (cd : (A.calculus s Z).CD (-R) ρ κ N)
    (n : 0 < N) (K : 0 ≤ κ) (p : 0 < c) (C : c*(2+1000*T) ≤ 2*ρ)
    (j : Smooth I (Ioi 0) u) (e : ∀ t > 0, timeD u t = A.operator s (u t))
    (d₀ : CMDiff ∞ g) (k : HasCompactSupport g)
    (w₀ : ∀ x, g x ^ 2 ≤ 1) {E : X → ℝ} (mE : Integrable E μ) {B₀ : ℝ} (bE : (∫ x, E x ∂μ) ≤ B₀)
    (e₀ : ∀ r ∈ Icc a t, ∀ x, splitWeight A Z T c (u r) x * max (Φ x - 1) 0 ≤ E x)
    (i : 0 < a) (l : a < t) (w : t ≤ T)
    {S : Set X} (sub : ∀ x ∉ S, g x = 0)
    (P : ∀ r ∈ Icc a T, Integrable (S.indicator (A.pair (u r) (u r))) μ ∧
      (∫ x, S.indicator (A.pair (u r) (u r)) x ∂μ) ≤ B) :
    c*(t-a)*(∫ x, Z.pair (u t) (u t) x * ((g*g)*(g*g)) x ∂μ) ≤
      (1+1000*T+2*|R| *T+4*κ/c)*B + B₀ := by
  exact varying_time s tr co cd n K p C j e d₀ k w₀
    (fun r hr => ⟨E,mE,bE,e₀ r hr⟩) i l w sub P

theorem split_time {Λ : ℝ} (tr : A.BoundedOverlap Z Λ) (lΛ : 0 ≤ Λ) (co : (A.calculus s Z).Commutes) (cd : (A.calculus s Z).CD (-R) ρ κ N)
    (n : 0 < N) (K : 0 ≤ κ) (p : 0 < c) (C : c*(2+1000*T) ≤ 2*ρ) (MΛ : c*T*Λ ≤ 1)
    (j : Smooth I (Ioi 0) u) (e : ∀ t > 0, timeD u t = A.operator s (u t))
    (d₀ : CMDiff ∞ g) (k : HasCompactSupport g)
    (w₀ : ∀ x, g x ^ 2 ≤ 1) {E : X → ℝ} (mE : Integrable E μ) (bE : (∫ x, E x ∂μ) ≤ 1)
    (e₀ : ∀ r ∈ Icc a t, ∀ x, splitWeight A Z T c (u r) x * max (A.pair g g x - 1) 0 ≤ E x)
    (i : 0 < a) (l : a < t) (w : t ≤ T)
    (P : ∀ r ∈ Icc a T, Integrable (A.pair (u r) (u r)) μ ∧
      (∫ x, A.pair (u r) (u r) x ∂μ) ≤ B) :
    c*(t-a)*(∫ x, Z.pair (u t) (u t) x * ((g*g)*(g*g)) x ∂μ) ≤
      (1+1000*T+2*|R| *T+4*κ/c)*B + 1 := by
  exact cost_time s ((tr.testCost lΛ d₀ MΛ).control d₀) co cd n K p C j e d₀ k w₀ mE bE
    (by simpa only [one_mul] using e₀) i l w (S:=univ) (by simp) (by simpa using P)
end DiffusionSymbol
end
end LiYau
