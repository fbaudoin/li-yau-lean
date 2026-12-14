import LiYau.SymbolFourthEstimate

/-! # Translation of signed solutions and removal of the positive offset -/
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
variable (A)
include s
local notation "Y" => VectorForm.horizontal
variable [I.Boundaryless]
open Curvature Curvature.Calculus
variable {u : ℝ → X → ℝ} {a b t R N c ρ κ : ℝ}
  {Z : DiffusionSymbol I X}
local notation "𝒟" => A.calculus s Z
local notation "g₀" => fun r => log ∘ u r
local notation "Q" => quantity 𝒟 (g₀) a b R c
variable (h : Smooth I (Ioi 0) u) (p : ∀ t > 0, ∀ x, 0 < u t x)
  (e : ∀ t > 0, timeD u t = A.operator s (u t))
include h p e
variable (j : (A.calculus s Z).Commutes) (cd : (A.calculus s Z).CD R ρ κ N)
  (n : 0 < N) (v : 0 < c) (l : b = 1+κ/c) (k : 3*c = 2*ρ)
include j cd n v l k
variable [CompleteSpace X] {P : ℝ → X → X → ℝ} (m : A.SubunitDistance)

include m


variable (F : A.Fourth μ u) (G : Z.Fourth μ u)
    (H₁ : FiniteSize μ (fun r x => (timeD u r x)^2))
include F G H₁
open FormData.IsDirichlet.Kernel
omit p in
theorem fourth_shift {δ ε : ℝ} (pos : 0 < ε) (low : ∀ t > 0, ∀ x, ε ≤ u t x + δ)
    (i : 0 < t) (x : X) :
    A.pair (u t) (u t) x / (u t x + δ)^2 + c*t * (Z.pair (u t) (u t) x / (u t x + δ)^2) ≤
      BG.coeff b R t * (timeD u t x / (u t x + δ)) + BG.errorTerm b N R t := by
  have U := shift_smooth h δ
  have z (r) (i : 0 < r) (y) : 0 < shift u δ r y := pos.trans_le (low r i y)
  have E (r) (i : 0 < r) : timeD (shift u δ) r = A.operator s (shift u δ r) := by
    rw [shift_time h _ i,e _ i]
    exact (A.op_translate s (h.slice i) δ).symm
  have transport {f g : ℝ → X → ℝ} (b : FiniteSize μ f) (j : ∀ t > 0, g t = f t) :
      FiniteSize μ g := by
    intro r t hr i
    obtain ⟨B,h⟩ := b r t hr i
    refine ⟨B,fun s hs => ?_⟩
    rw [j s (hr.trans_le hs.1)]
    exact h s hs
  have S (D : DiffusionSymbol I X) (d : D.Fourth μ u) : D.Fourth μ (shift u δ) :=
    transport d fun t ht => funext fun y => congrArg (· ^ 2) (D.shift_energy (h.slice ht) δ y)
  have W : FiniteSize μ (fun r x => (timeD (shift u δ) r x)^2) :=
    transport H₁ (fun r hr => by rw [shift_time h δ hr])
  have L := fourth_estimate A s U z E j cd n v l k m (S A F) (S Z G) W pos low i x
  have R' (D : DiffusionSymbol I X) :
      D.pair (log ∘ shift u δ t) (log ∘ shift u δ t) x = D.pair (u t) (u t) x / (u t x + δ)^2 := by
    rw [D.log_energy (U.slice i) (z _ i),show shift u δ t = (fun y => u t y + δ) from rfl,
      D.shift_energy (h.slice i)]
  have H : timeD (fun r => log ∘ shift u δ r) t x = timeD u t x / (u t x + δ) := by
    exact ((timeD_has (U t i x)).log (z _ i x).ne').deriv.trans
      (by rw [shift_time h δ i];rfl)
  rw [R',R',H] at L
  exact L
theorem fourth_positive (i : 0 < t) (x : X) :
    A.pair (log ∘ u t) (log ∘ u t) x + c*t * Z.pair (log ∘ u t) (log ∘ u t) x ≤
      BG.coeff b R t * timeD (g₀) t x + BG.errorTerm b N R t := by
  let T := 𝓝[>] (0:ℝ)
  let F₀ := fun (D : DiffusionSymbol I X) ε =>
    D.pair (u t) (u t) x / (u t x + ε)^2
  have conv (D : DiffusionSymbol I X) : Tendsto (F₀ D) T
      (𝓝 (D.pair (log ∘ u t) (log ∘ u t) x)) := by
    rw [D.log_energy (h.slice i) (p t i)]
    have z : ContinuousAt (F₀ D) 0 :=
      continuousAt_const.div ((continuousAt_const.add continuousAt_id).pow 2)
        (show (u t x + 0)^2 ≠ 0 by simpa using (p _ i x).ne')
    simpa [F₀] using z.continuousWithinAt (s:=Ioi 0) |>.tendsto
  have G₀ : Tendsto (fun ε => timeD u t x / (u t x + ε)) T (𝓝 (timeD (g₀) t x)) := by
    have r := ((timeD_has (h t i x)).log (p _ i x).ne').deriv
    have z : ContinuousAt (fun ε => timeD u t x / (u t x + ε)) 0 :=
      continuousAt_const.div (continuousAt_const.add continuousAt_id) (show u t x + 0 ≠ 0 by simpa using (p _ i x).ne')
    simpa [timeD,r] using z.continuousWithinAt (s:=Ioi 0) |>.tendsto
  apply le_of_tendsto_of_tendsto ((conv A).add ((conv Z).const_mul (c*t)))
    ((G₀.const_mul _).add_const _)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have a : 0 < ε := hε
  exact fourth_shift A s h e j cd n v l k m F G H₁ a
    (δ:=ε) (fun r hr y => le_add_of_nonneg_left (p r hr y).le) i x

end DiffusionSymbol
end
end LiYau
