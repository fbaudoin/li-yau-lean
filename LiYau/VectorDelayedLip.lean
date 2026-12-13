import LiYau.VectorCompactBounds

/-! # Sharp Lipschitz decay after an arbitrary positive waiting time -/
open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau.VectorForm
noncomputable section
variable {E H X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  [Fintype ι] {V : ι → Field I X} {A : ι → X → ℝ}
  [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
  [FiniteDimensional ℝ E] [LocallyCompactSpace X] [SecondCountableTopology X]
  [μ.Regular] [μ.IsOpenPosMeasure] [CompactSpace X]
  {f : X → ℝ} {r : ℝ}
open FormData.IsDirichlet
variable (B : ∀ i, Adjoint μ (V i) (A i))
  {p : ℝ → X → X → ℝ} (K : (dirichlet μ V (adjointsOf B)).Kernel p)
  [I.Boundaryless] {s t : ℝ}
local notation "H₂" => Lp ℝ 2 μ
local notation "D₁" => (dirichlet μ V (adjointsOf B))
local notation "d₁" => (dominant (adjointsOf B))
include B K

variable [Nontrivial X] (q : WeakRegular μ V) (w : SubunitDistance V)
    (l : IsLeast (form μ V).positiveSpectrum r)
include q w l

theorem delayed_lip (j : 0 < s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t > 2*s, ∀ f : X → ℝ, MemLp f 2 μ → ∀ a : ℝ, ∀ x y,
      |(∫ z, p t x z * f z ∂μ) - ∫ z, p t y z * f z ∂μ| ≤
        C * exp (-(r*t)) * (∫ z, |f z - a| ∂μ) * dist x y := by
  obtain ⟨C,c,i⟩ := q.heat_lip B K w j
  obtain ⟨D,d,b⟩ := heat_lone B K j
  refine ⟨C * D * exp (r*(2*s)),by positivity,fun t h f m a x y => ?_⟩
  let v : H₂ := (m.sub (memLp_const a)).toLp _
  have e : ⇑v =ᵐ[μ] fun x => f x - a := MemLp.coeFn_toLp _
  have z : ‖(D₁).heat s v‖ ≤ D * (∫ z, |f z - a| ∂μ) := b _ (m.sub (memLp_const a))
  have p₁ : 0 < t-2*s := sub_pos.mpr h
  obtain ⟨g,u,n,t₁⟩ := centered_decay B K w l p₁ ((D₁).heat s v)
  have f₁ (x : X) : (∫ y, p s x y * g y ∂μ) =
      (∫ y, p t x y * f y ∂μ) - a - u := by
    rw [shifted_pair B K w j (Lp.memLp _) t₁,← (D₁).heat_add p₁.le j.le,
      split_pair B K j (add_pos p₁ j),show s + (t - 2*s + s) = t by ring,
      shifted_pair B K w (by linarith : 0 < t) m e]
  have z₁ := i g x y
  rw [f₁ x,f₁ y,sub_sub_sub_cancel_right,sub_sub_sub_cancel_right] at z₁
  refine z₁.trans (mul_le_mul_of_nonneg_right ?_ dist_nonneg)
  refine (mul_le_mul_of_nonneg_left (n.trans (mul_le_mul_of_nonneg_left z
    (exp_pos _).le)) c.le).trans_eq ?_
  rw [show -(r*(t-2*s)) = r*(2*s) + -(r*t) by ring,exp_add]
  ring


theorem delayed_gradient
    (a : ∃ P : ℝ, 0 ≤ P ∧ ∀ f : X → ℝ, CMDiff ∞ f → ∃ z : ℝ,
      (∫ y, |f y - z| ∂μ) ≤ P * ∫ z, horizontalNorm V f z ∂μ)
    (j : 0 < s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ≥ s, ∀ f : X → ℝ, CMDiff ∞ f →
      ∀ x, horizontalNorm V (fun z => ∫ y, p t z y * f y ∂μ) x ≤
        C * exp (-(r*t)) * ∫ y, p t x y * horizontalNorm V f y ∂μ := by
  have v : 0 < s/3 := by positivity
  obtain ⟨C,c,i⟩ := delayed_lip B K q w l v
  obtain ⟨m,n,b⟩ := heat_positive B K w v
  obtain ⟨P,u,a⟩ := a
  refine ⟨C*P/m,by positivity,fun t h f d x => ?_⟩
  have ht := j.trans_le h
  have k := d.continuous.memLp_of_hasCompactSupport (μ := μ) (p := 2)
    (HasCompactSupport.of_compactSpace _)
  obtain ⟨z,e⟩ := a f d
  have y := i t (by linarith) f k z
  have g : 0 ≤ ∫ y, |f y - z| ∂μ := integral_nonneg (fun _ => abs_nonneg _)
  have p₁ := slope_bound w (q.pair B K ht k)
    (by positivity : 0 ≤ C * exp (-(r*t)) * ∫ y, |f y - z| ∂μ) y x
  have p₂ : m * (∫ y, horizontalNorm V f y ∂μ) ≤ ∫ y, p t x y * horizontalNorm V f y ∂μ := by
    have H := (horizontalNorm_continuous V d).memLp_of_hasCompactSupport (μ := μ) (p := 2)
      (HasCompactSupport.of_compactSpace _)
    rw [← integral_const_mul]
    exact integral_mono ((H.integrable (by norm_num)).const_mul _) ((K.mem ht x).integrable_mul H)
      (fun y => mul_le_mul_of_nonneg_right (b t (by linarith) x y) (Real.sqrt_nonneg _))
  refine p₁.trans ((mul_le_mul_of_nonneg_left e (by positivity)).trans ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left p₂ (by positivity))
  exact le_of_eq (by field_simp)

end
end LiYau.VectorForm
