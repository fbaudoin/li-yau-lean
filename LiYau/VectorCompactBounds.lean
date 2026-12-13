import LiYau.VectorCenterDecay

/-! # Two fixed-time estimates on the compact heat kernel -/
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

omit [μ.IsOpenPosMeasure] [I.Boundaryless] in
theorem heat_lone (j : 0 < s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : X → ℝ, ∀ h : MemLp f 2 μ,
      ‖(D₁).heat s (h.toLp f)‖ ≤ C * ∫ z, |f z| ∂μ := by
  obtain ⟨M,b⟩ := isCompact_univ.exists_bound_of_continuousOn (K.spatial _ j).continuousOn
  let v : H₂ := (memLp_const (μ := μ) (p := 2) (1 : ℝ)).toLp _
  have e : ⇑v =ᵐ[μ] fun _ => (1:ℝ) := MemLp.coeFn_toLp _
  refine ⟨|M| * ‖v‖,by positivity,fun f h => ?_⟩
  rw [mul_right_comm]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [e,K.pair_version h j] with x a i
  rw [i,a,norm_one,mul_one,← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans (integral_mono
    ((K.mem j x).integrable_mul h).norm (((h.integrable (by norm_num)).abs).const_mul _) ?_)
  intro y
  dsimp only
  rw [norm_mul,Real.norm_eq_abs (f y)]
  exact mul_le_mul_of_nonneg_right ((b (x,y) (mem_univ _)).trans (le_abs_self M)) (abs_nonneg _)

theorem heat_positive [Nonempty X] (w : SubunitDistance V) (j : 0 < s) :
    ∃ m : ℝ, 0 < m ∧ ∀ t > s, ∀ x y, m ≤ p t x y := by
  let G := (K.intrinsicGradient _ _ (w.intrinsic (adjointsOf B))).borel
  have e (u : ℝ) (i : 0 < u) : G.p u = p u := K.intrinsicHeat_pos_eq _ _
    (w.intrinsic (adjointsOf B)) i
  obtain ⟨z,_,l⟩ := isCompact_univ.exists_isMinOn univ_nonempty (K.spatial _ j).continuousOn
  obtain ⟨M,b⟩ := isCompact_univ.exists_bound_of_continuousOn (K.spatial _ j).continuousOn
  refine ⟨_,K.pos s j z.1 z.2,fun t h x y => ?_⟩
  rw [← e _ (j.trans h)]
  exact G.p_lower j h (fun x y => by rw [e _ j]; exact l (mem_univ (x,y)))
    (M := M) (fun x y => by rw [e _ j]; exact (le_abs_self _).trans (b (x,y) (mem_univ _)))
    G.compact_mass x y


theorem shifted_pair (w : SubunitDistance V) (j : 0 < s) {a : ℝ} {u : H₂}
    (h : MemLp f 2 μ) (e : ⇑u =ᵐ[μ] fun x => f x - a) (x : X) :
    (∫ y, p s x y * u y ∂μ) = (∫ y, p s x y * f y ∂μ) - a := by
  calc
    _ = ∫ y, p s x y * f y - p s x y * a ∂μ := by
      apply integral_congr_ae
      filter_upwards [e] with y i
      rw [i,mul_sub]
    _ = _ := by
      erw [integral_sub ((K.mem j x).integrable_mul h)
        (((K.mem j x).integrable (by norm_num)).mul_const _),
        integral_mul_const,compact_mass B K w j,one_mul]
      rfl

omit [CompactSpace X] [I.Boundaryless] in
theorem split_pair (j : 0 < s) (h : 0 < t) (v : H₂) (x : X) :
    (∫ y, p s x y * (D₁).heat t v y ∂μ) = (∫ y, p (s+t) x y * v y ∂μ) := by
  have a := K.heat_version j ((D₁).heat t v)
  rw [← (D₁).heat_add j.le h.le] at a
  have b := a.symm.trans (K.heat_version (add_pos j h) v)
  rw [K.pair_eq j _ (EventuallyEq.refl _ _),K.pair_eq (add_pos j h) _ (EventuallyEq.refl _ _)]
  exact congrFun (Measure.eq_of_ae_eq b
    (by simpa only [← K.pair_eq j _ (EventuallyEq.refl _ _)] using
      K.pair_continuous j (v := (D₁).heat t v) EventuallyEq.rfl)
    (by simpa only [← K.pair_eq (add_pos j h) _ (EventuallyEq.refl _ _)] using
      K.pair_continuous (add_pos j h) (v := v) EventuallyEq.rfl)) x

end
end LiYau.VectorForm
