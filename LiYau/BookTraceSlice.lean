import LiYau.BookWeakTrace
import LiYau.BookEuclidParts

/-! # Integration of Lipschitz derivatives along a normal ray and a parallel slice -/
open Set Filter Topology MeasureTheory Metric Real
open scoped ENNReal NNReal
namespace LiYau.Book
noncomputable section
variable {N d : ℕ} {r s t v D A δ : ℝ} {same : Bool}
open WithLp
variable {u v w : Flat d}
variable {i j : Fin N}
variable {x y : Point N d}
variable {f g : Point N d → ℝ} {K L : ℝ≥0}
open scoped ContDiff
variable {G : Point N d → Flat d} {F φ : Flat d → ℝ} {D₀ : Flat d → Flat d}
local notation "τ" => (volume : Measure (Flat d))
local notation "σ" => (volume : Measure (Base d))
variable {T : Base d → ℝ}

theorem normal_integral {u : ℝ → ℝ} (l : LipschitzWith K u) (k : HasCompactSupport u) :
    (∫ t in Ioi (0 : ℝ), deriv u t) = -u 0 := by
  obtain ⟨r,h⟩ := k.isCompact.isBounded.subset_ball (0:ℝ)
  let R := |r|+1
  have p : 0 ≤ R := by unfold R; positivity
  have b (x : ℝ) (i : R ≤ x) : x ∉ tsupport u := by
    intro m
    have e := mem_ball.mp (h m)
    rw [Real.dist_eq,sub_zero] at e
    unfold R at i
    linarith [le_abs_self x,le_abs_self r]
  have e : (∫ t in Ioi (0:ℝ), deriv u t) = ∫ t in Ioc (0:ℝ) R, deriv u t := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Iic R)
      (μ := volume.restrict (Ioi (0:ℝ))) (f := deriv u)
      (fun x i => deriv_of_notMem_tsupport (b x (le_of_not_ge i))),
      Measure.restrict_restrict measurableSet_Iic,inter_comm,Ioi_inter_Iic]
  rw [e,← intervalIntegral.integral_of_le p,
    l.lipschitzOnWith.absolutelyContinuousOnInterval.integral_deriv_eq_sub,
    image_eq_zero_of_notMem_tsupport (b R le_rfl),zero_sub]

theorem parallel_integral {u : Base d → ℝ} (l : LipschitzWith K u) (k : HasCompactSupport u)
    (w : Base d) : (∫ z, lineDeriv ℝ u z w) = 0 := by
  have e := Euclidean.parts l k (φ := fun _ => 1) contDiff_const w
  simp only [lineDeriv,deriv_const,zero_mul,integral_zero,one_mul,eq_neg_iff_add_eq_zero,
    zero_add] at e
  refine Eq.trans (integral_congr_ae ?_) e
  filter_upwards [l.ae_differentiableAt] with x a
  rw [real_inner_comm,grad_line a]

theorem half_prod (d : ℕ) :
    MeasurePreserving (toLp 2 : Page d → Flat d)
      ((volume : Measure (Base d)).prod (volume.restrict (Ioi (0:ℝ)))) (half d) := by
  have a := (volume_preserving_toLp (Base d) ℝ).restrict_preimage (upper_open d).measurableSet
  rw [Measure.volume_eq_prod,show (toLp 2 : Page d → Flat d) ⁻¹' upper d =
    univ ×ˢ Ioi (0:ℝ) by ext; simp [upper],← Measure.prod_restrict,Measure.restrict_univ] at a
  exact a


def normal (d : ℕ) : Flat d := toLp 2 (0,1)

theorem slice_isometry (s : ℝ) :
    Isometry (fun z : Base d => (toLp 2 (z,s) : Flat d)) := by
  apply Isometry.of_dist_eq
  intro u v
  simp [prod_dist_eq_of_L2]

theorem ray_isometry (z : Base d) :
    Isometry (fun t : ℝ => (toLp 2 (z,t) : Flat d)) := by
  apply Isometry.of_dist_eq
  intro u v
  simp [prod_dist_eq_of_L2]

theorem compact_slice {E : Type} [MetricSpace E] [CompleteSpace E] {p : E → Flat d}
    (i : Isometry p) (k : HasCompactSupport F) : HasCompactSupport (F ∘ p) := by
  apply HasCompactSupport.of_support_subset_isCompact
    (i.isClosedEmbedding.isCompact_preimage k.isCompact)
  exact fun z h => subset_tsupport F h

theorem normal_line (F : Flat d → ℝ) (z : Base d) (t : ℝ) :
    lineDeriv ℝ F (toLp 2 (z,t)) (normal d) =
      deriv (fun s => F (toLp 2 (z,s))) t := by
  let f (s : ℝ) := F (toLp 2 (z,s))
  have e : (fun r : ℝ => F (toLp 2 (z,t) + r • normal d)) = fun r => f (t+r) := by
    funext r
    unfold f
    congr 1
    apply ofLp_injective
    simp [normal]
  rw [lineDeriv,e,deriv_comp_const_add]
  simp [f]

theorem parallel_line (F : Flat d → ℝ) (z w : Base d) (t : ℝ) :
    lineDeriv ℝ F (toLp 2 (z,t)) (edge w) =
      lineDeriv ℝ (fun y => F (toLp 2 (y,t))) z w := by
  unfold lineDeriv
  congr 1
  funext r
  congr 1
  apply ofLp_injective
  simp [edge]

end
end LiYau.Book
