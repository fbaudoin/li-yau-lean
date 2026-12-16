import LiYau.Vector.Control

/-! # The dual symbol speed and absolutely continuous paths -/
open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau
noncomputable section
variable {E H X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
namespace VectorForm
variable {v : Field I X} [Fintype ι] {V : ι → Field I X}
  {f g : X → ℝ} {x : X}
variable {y z : X} {r : ℝ} {a : ι → ℝ}
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {φ : X → F}
variable {K T : Set X} {L : ι → ℝ} {γ : ℝ → X} {u w : ℝ}
variable {σ : ℝ → ℝ} {a b : ℝ}

/-- The polar bound on tangent vectors, without choosing a velocity decomposition. -/
def SpeedLE (V : ι → Field I X) (x : X) (v : TangentSpace I x) (r : ℝ) : Prop :=
  ∀ ξ : TangentSpace I x →L[ℝ] ℝ, (∑ i, (ξ ((V i).val x))^2) ≤ 1 → |ξ v| ≤ r

def HasSpeed (V : ι → Field I X) (γ : ℝ → X) (t r : ℝ) : Prop :=
  ∃ v : TangentSpace I (γ t), HasMFDerivAt 𝓘(ℝ,ℝ) I γ t
    ((1 : ℝ →L[ℝ] ℝ).smulRight v) ∧ SpeedLE V (γ t) v r

/-- Absolute continuity tested in smooth Euclidean coordinates, with integrable
majorant for the dual symbol speed. No regularity is asked in the control metric. -/
structure ACPath (V : ι → Field I X) (γ : ℝ → X) (σ : ℝ → ℝ) (a b : ℝ) : Prop where
  ordered : a ≤ b
  continuous : ContinuousOn γ (Icc a b)
  ac : ∀ (n : ℕ) (φ : X → EuclideanSpace ℝ (Fin n)), CMDiff ∞ φ →
    AbsolutelyContinuousOnInterval (φ ∘ γ) a b
  integrable : IntervalIntegrable σ volume a b
  speed : ∀ᵐ t : ℝ, t ∈ Icc a b → HasSpeed V γ t (σ t)

/-- Infimum of the integrated speed bounds on the fixed unit interval. -/
def SubunitDistance (V : ι → Field I X) : Prop :=
  ∀ x y, IsGLB {r : ℝ | ∃ γ σ, ACPath V γ σ 0 1 ∧ γ 0 = x ∧ γ 1 = y ∧
    r = ∫ t in (0:ℝ)..1, σ t} (dist x y)

theorem SpeedLE.nonneg {v : TangentSpace I x} (p : SpeedLE V x v r) : 0 ≤ r := by
  simpa using p 0 (by simp)

theorem SpeedLE.control (V : ι → Field I X) (x : X) {α : ι → ℝ} (j : (∑ i, α i ^ 2) ≤ 1)
    (p : 0 ≤ r) : SpeedLE V x (r • ∑ i, α i • (V i).val x) r := by
  intro ξ m
  rw [map_smul,smul_eq_mul,abs_mul,abs_of_nonneg p,map_sum]
  apply mul_le_of_le_one_right p
  simp only [map_smul,smul_eq_mul]
  apply le_of_sq_le_sq _ zero_le_one
  rw [sq_abs,one_pow]
  exact (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ α (fun i => ξ ((V i).val x))).trans
    ((mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ => sq_nonneg _) j).trans m)

set_option backward.isDefEq.respectTransparency false in
theorem HasSpeed.test {t : ℝ} (p : HasSpeed V γ t r) (c : CMDiff ∞ f)
    (j : horizontalPair V f f (γ t) ≤ 1) :
    ∃ d : ℝ, HasDerivAt (f ∘ γ) d t ∧ |d| ≤ r := by
  obtain ⟨v,h,s⟩ := p
  refine ⟨mvfderiv I f (γ t) v,?_,s _ (by simpa only [horizontalPair,horizontal,sq] using j)⟩
  have b := ((c (γ t)).mdifferentiableAt (by simp)).hasMFDerivAt
  have l := ((b.comp t h).hasFDerivAt).hasDerivAt
  convert l using 1 <;> try rfl
  change _ = mvfderiv I f (γ t) ((1:ℝ) • v)
  rw [one_smul]

end VectorForm
end
end LiYau
