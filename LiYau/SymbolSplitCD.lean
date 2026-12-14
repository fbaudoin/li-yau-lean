import LiYau.SymbolSplitScalar

/-! # Localized curvature estimate with different weights on the two energies -/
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

variable {Z : DiffusionSymbol I X} {ρ κ R N T c r : ℝ} [IsLocallyFiniteMeasure μ]

def firstFlux (A : DiffusionSymbol I X) (s : SmoothDensity I μ ν) (f v g : X → ℝ) (x : X) :=
  v x*g x - A.operator s f x*g x - A.pair f g x

include s in
omit [I.Boundaryless] in
theorem firstFlux_test {v : X → ℝ} (h : CMDiff ∞ f) (j : Continuous v)
    (d : CMDiff ∞ g) (k : HasCompactSupport g) :
    Integrable (firstFlux A s f v g) μ ∧
    (∫ x, firstFlux A s f v g x ∂μ) = ∫ x, v x * g x ∂μ := by
  have P := (j.mul d.continuous).integrable_of_hasCompactSupport (μ:=μ) k.mul_left
  have Q := ((A.op_smooth s h).continuous.mul d.continuous).integrable_of_hasCompactSupport
    (μ:=μ) k.mul_left
  have U := (A.pair_reg h d).continuous.integrable_of_hasCompactSupport
    (μ:=μ) (show HasCompactSupport (A.pair f g) by
      rw [show A.pair f g = A.pair g f from funext (A.pair_comm _ _)]
      exact A.pair_support _ k)
  refine ⟨(P.sub Q).sub U,?_⟩
  unfold firstFlux
  erw [integral_sub (P.sub Q) U,integral_sub P Q,A.op_parts s h d k,sub_neg_eq_add,sub_add_cancel]
  rfl

def splitWeight (A Z : DiffusionSymbol I X) (T c : ℝ) (f : X → ℝ) (x : X) :=
  1000*T*A.pair f f x + 1000*c*T^2*Z.pair f f x

include s
set_option maxHeartbeats 900000 in
theorem cost_cd {Φ : X → ℝ} (tr : A.LiftControl Z g (c*T) Φ) (co : (A.calculus s Z).Commutes)
    (cd : (A.calculus s Z).CD (-R) ρ κ N)
    (n : 0 < N) (K : 0 ≤ κ) (p : 0 < c) (h : 0 < r) (t : r ≤ T)
    (C : c*(2+1000*T) ≤ 2*ρ) (j : CMDiff ∞ f) (d : CMDiff ∞ g) (k : HasCompactSupport g)
    (w : ∀ x, g x ^ 2 ≤ 1) {E : X → ℝ} (mE : Integrable E μ)
    (e : ∀ x, splitWeight A Z T c f x * max (Φ x - 1) 0 ≤ E x)
    {S : Set X} (sub : ∀ x ∉ S, g x = 0) (i : Integrable (S.indicator (A.pair f f)) μ) :
    let v := g*g
    let G := fun B : DiffusionSymbol I X => B.pair f f
    let V := fun (B : DiffusionSymbol I X) x => 2 * B.pair f (A.operator s f) x
    (∫ x, G A x * v x ∂μ) + r*(∫ x, V A x * v x ∂μ) +
    2*c*r*(∫ x, G Z x * (v*v) x ∂μ) + c*r^2*(∫ x, V Z x * (v*v) x ∂μ) ≤
      (1+1000*T+2*|R| *T+4*κ/c)*(∫ x, S.indicator (G A) x ∂μ) + ∫ x, E x ∂μ := by
  intro v G V
  have dv : CMDiff ∞ v := d.mul d
  have kv : HasCompactSupport v := k.mul_right
  have a := ((A.pair_reg j j).continuous.mul dv.continuous).integrable_of_hasCompactSupport
    (μ:=μ) kv.mul_left
  have z := ((Z.pair_reg j j).continuous.mul (dv.mul dv).continuous).integrable_of_hasCompactSupport
    (μ:=μ) kv.mul_right.mul_left
  have D (B : DiffusionSymbol I X) : Continuous (V B) :=
    continuous_const.mul (B.pair_reg j (A.op_smooth s j)).continuous
  obtain ⟨l,L⟩ := firstFlux_test (A:=A) s (A.pair_reg j j) (D A) dv kv
  obtain ⟨m,M⟩ := firstFlux_test (A:=A) s (Z.pair_reg j j) (D Z) (dv.mul dv) kv.mul_right
  erw [← L,← M,← integral_const_mul,← integral_const_mul,← integral_const_mul,
    ← integral_const_mul,← integral_add (i.const_mul _) mE,← integral_add a (l.const_mul _),
    ← integral_add (a.add (l.const_mul _)) (z.const_mul _),
    ← integral_add ((a.add (l.const_mul _)).add (z.const_mul _)) (m.const_mul _)]
  apply integral_mono (((a.add (l.const_mul _)).add (z.const_mul _)).add (m.const_mul _))
    ((i.const_mul _).add mE)
  intro x
  have P := A.pair_nonneg f x
  have J := Z.pair_nonneg f x
  have D := A.pair_nonneg g x
  have F := h.trans_le t
  have D₀ := D.trans (tr.2.1 x)
  have U := split_scalar (b:=2) P J p h t (w x) D₀ K C (Or.inr rfl) (mul_one _)
    (fun _ hv hv₁ => cost_mix s co cd n tr K j d x hv hv₁ (g x) (Or.inr rfl))
  have L₁ : (if g x ^ 2 = 1 then g x ^ 2 else (1:ℝ)) = 1 := by split <;> simp_all only
  rw [L₁] at U
  have Q := e x
  unfold splitWeight at Q
  change G A x * v x + r * firstFlux A s (G A) (V A) v x +
    2*c*r*(G Z x*(v*v) x) + c*r^2 * firstFlux A s (G Z) (V Z) (v*v) x ≤
    _ * S.indicator (G A) x + E x
  simp only [firstFlux,G,V,A.pair_leibniz (Z.pair_reg j j) dv dv,v,
    A.pair_leibniz (A.pair_reg j j) d d,A.pair_leibniz (Z.pair_reg j j) d d,
    A.pair_comm (A.pair f f) g,A.pair_comm (Z.pair f f) g,Pi.mul_apply]
  by_cases hx : x ∈ S
  · rw [indicator_of_mem hx]
    linarith only [U,Q,mul_le_mul_of_nonneg_left (w x)
      (show 0 ≤ (1+2*|R| *T)*A.pair f f x by positivity),
    mul_le_mul_of_nonneg_left (le_max_left (Φ x - 1) 0)
      (show 0 ≤ 1000*T*A.pair f f x by positivity),
    mul_le_mul_of_nonneg_left (w x)
      (show 0 ≤ 1000*c*T^2*Z.pair f f x*max (Φ x - 1) 0 by positivity)]
  simp only [indicator_of_notMem hx,sub x hx,mul_zero,zero_mul,sub_zero,add_zero,zero_add]
  exact le_trans (by positivity) Q

theorem split_cd {Λ : ℝ} (tr : A.BoundedOverlap Z Λ) (lΛ : 0 ≤ Λ) (co : (A.calculus s Z).Commutes)
    (cd : (A.calculus s Z).CD (-R) ρ κ N)
    (n : 0 < N) (K : 0 ≤ κ) (p : 0 < c) (h : 0 < r) (t : r ≤ T)
    (C : c*(2+1000*T) ≤ 2*ρ) (MΛ : c*T*Λ ≤ 1) (j : CMDiff ∞ f) (d : CMDiff ∞ g) (k : HasCompactSupport g)
    (w : ∀ x, g x ^ 2 ≤ 1) {E : X → ℝ} (mE : Integrable E μ)
    (e : ∀ x, splitWeight A Z T c f x * max (A.pair g g x - 1) 0 ≤ E x)
    (i : Integrable (A.pair f f) μ) :
    let v := g*g
    let G := fun B : DiffusionSymbol I X => B.pair f f
    let V := fun (B : DiffusionSymbol I X) x => 2 * B.pair f (A.operator s f) x
    (∫ x, G A x * v x ∂μ) + r*(∫ x, V A x * v x ∂μ) +
    2*c*r*(∫ x, G Z x * (v*v) x ∂μ) + c*r^2*(∫ x, V Z x * (v*v) x ∂μ) ≤
      (1+1000*T+2*|R| *T+4*κ/c)*(∫ x, G A x ∂μ) + ∫ x, E x ∂μ := by
  simpa only [indicator_univ,one_mul] using
    cost_cd s ((tr.testCost lΛ d MΛ).control d) co cd n K p h t C j d k w mE
      (by simpa only [one_mul] using e) (S:=univ) (by simp) (by simpa using i)
end DiffusionSymbol
end
end LiYau
