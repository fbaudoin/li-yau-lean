import LiYau.TransportVariation

/-! # Control of the last segment of a family of paths -/
open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau.VectorForm.Transport
noncomputable section
variable {E P ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P] {x : E} {s : P} {F : P × E → E}
  {U W : Set E}
local notation "J" => 𝓘(ℝ,E)
variable [MeasurableSpace E] [BorelSpace E] (ν : Measure E) [ν.IsAddHaarMeasure]
variable [Fintype ι] {V : ι → Field 𝓘(ℝ,E) E} {u : E}
  {M : E × E → E} {G : ℝ × E → E}
local notation "τ" => (volume : Measure ℝ)

def Tracks (G : ℝ × E → E) (v : Field J E) (z : ℝ × E) :=
  HasDerivAt (fun t => G (t,z.2)) (show E from v.val (G z)) z.1

def traceMap (G : ℝ × E → E) (M : E × E → E) (z : (ℝ × E) × E) :=
  G (z.1.1,M (z.1.2,z.2))

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem hbound (V : ι → Field J E) (i : ι) (f : E → ℝ) (x : E) :
    |horizontal (V i) f x| ≤ horizontalNorm V f x := by
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs,sq]
  exact Finset.single_le_sum (f := fun i => horizontal (V i) f x * horizontal (V i) f x)
    (fun _ _ => mul_self_nonneg _) (Finset.mem_univ _)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem velocity {v : Field J E} (f : E → ℝ) (c : ContDiff ℝ ∞ f) {z : ℝ × E}
    (j : Tracks G v z) :
    HasDerivAt (fun t => f (G (t,z.2))) (horizontal v f (G z)) z.1 := by
  unfold horizontal
  rw [mvfderiv_eq_fderiv]
  exact (c.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt _ j

theorem action (a : E) (i : ι) {d C : ℝ} (k : IsCompact W)
    (g : ∀ y, G (0,y) = y)
    (j : ∀ t ∈ Icc (-d) d, ∀ y ∈ W, Tracks G (V i) (t,M (a,y)))
    (e : ContinuousOn (fun z : ℝ × E => G (z.1,M (a,z.2))) (Icc (-d) d ×ˢ W))
    (p : ContinuousOn (fun y => M (a,y)) W)
    {t : ℝ} (l : t ∈ Icc (-d) d)
    {f : E → ℝ} (c : ContDiff ℝ ∞ f)
    (b : ∀ s ∈ Icc (-d) d, (∫ y in W, horizontalNorm V f (G (s,M (a,y))) ∂ν) ≤ C) :
    (∫ y in W, |f (G (t,M (a,y))) - f (M (a,y))| ∂ν) ≤ (τ).real (Icc (-d) d) * C := by
  have r := horizontalNorm_continuous V c.contMDiff
  have h := horizontal_continuous (V i) c.contMDiff
  have m : ContinuousOn (fun y => G (t,M (a,y))) W :=
    e.comp (continuous_const.prodMk continuous_id).continuousOn (fun y i => ⟨l,i⟩)
  apply integrated ν (g := fun z => horizontalNorm V f (G (z.1,M (a,z.2)))) k
    isCompact_Icc (r.comp_continuousOn e)
    ((c.continuous.comp_continuousOn m).sub (c.continuous.comp_continuousOn p)).abs _ b
  intro y w
  have n : ContinuousOn (fun t => G (t,M (a,y))) (Icc (-d) d) :=
    e.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ z => ⟨z,w⟩)
  simpa only [g,Pi.sub_apply,Function.comp_apply] using variation (f := fun t => f (G (t,M (a,y)))) l
    (fun t s => velocity f c (j t s y w)) (h.comp_continuousOn n)
    (r.comp_continuousOn n) (fun _ _ => hbound V i f _)

end
end LiYau.VectorForm.Transport
