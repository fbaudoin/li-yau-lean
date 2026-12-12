import LiYau.IntervalGeneratorHeat
import LiYau.PoissonLocal

/-! # Integrated gradient estimates for the Neumann heat flow -/

open MeasureTheory Set Filter Topology
namespace LiYau.Interval

variable {f g : X → ℝ} {T : ℝ} {φ : ℝ → ℝ}

theorem integrated_lip (i : Integrable g volume) (ht : 0 < T)
    (h : ∀ s ∈ Ioc 0 T, ∀ᵐ x ∂volume, Real.sqrt (gamma (heat s g) x) ≤ φ s)
    (hi : IntervalIntegrable φ volume 0 T) :
    0 ≤ (∫ s in (0:ℝ)..T, φ s) ∧
    LipschitzWith (∫ s in (0:ℝ)..T, φ s).toNNReal
      (fun x => ∫ s in (0:ℝ)..T, heat s g x) := by
  have pos (s) (hs : s ∈ Ioc 0 T) : 0 ≤ φ s := by
    obtain ⟨x,hx⟩ := (h s hs).exists
    exact (Real.sqrt_nonneg _).trans hx
  have bd (x y : X) (s) (hs : s ∈ Ioc 0 T) :
      ‖heat s g x - heat s g y‖ ≤ φ s * dist x y := by
    obtain ⟨a,_,e,_⟩ := heat_poisson hs.1 i
    have hg : ∀ᵐ z ∂volume, gamma (heat s g) z ≤ (φ s)^2 := by
      filter_upwards [h s hs] with z hz
      exact (Real.sq_sqrt (show 0 ≤ gamma (heat s g) z from sq_nonneg _)).symm.le.trans
        (pow_le_pow_left₀ (Real.sqrt_nonneg _) hz 2)
    have l := lip_of_gamma (heat_continuous hs.1 i) (localForm_iff.mpr ⟨a,e⟩) hg
    rw [← dist_eq_norm]
    simpa only [Real.sqrt_sq (pos s hs),Real.coe_toNNReal _ (pos s hs)] using l.dist_le_mul x y
  have nn : 0 ≤ ∫ s in (0:ℝ)..T, φ s := by
    rw [intervalIntegral.integral_of_le ht.le]
    exact integral_nonneg_of_ae ((ae_restrict_mem measurableSet_Ioc).mono pos)
  have ix (x : X) : IntervalIntegrable (fun s => heat s g x) volume 0 T := by
    obtain ⟨y,iy⟩ := (heat_time_ae i ht).exists
    apply ((hi.mul_const (dist x y)).add iy.norm).mono_fun
    · rw [uIoc_of_le ht.le]
      exact ((heat_time_cont i x).mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc
    rw [uIoc_of_le ht.le]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    apply le_trans _ (le_abs_self _)
    exact (norm_le_norm_sub_add _ (heat s g y)).trans (add_le_add_left (bd x y s hs) _)
  refine ⟨nn,LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  rw [dist_eq_norm,← intervalIntegral.integral_sub (ix x) (ix y),Real.coe_toNNReal _ nn,
    ← intervalIntegral.integral_mul_const]
  exact intervalIntegral.norm_integral_le_of_norm_le ht.le (ae_of_all _ (bd x y))
    (hi.mul_const _)

theorem semigroup_int (p : generator f g) (ht : 0 < T)
    (h : ∀ s ∈ Ioc 0 T, ∀ᵐ x ∂volume, Real.sqrt (gamma (heat s g) x) ≤ φ s)
    (hi : IntervalIntegrable φ volume 0 T) :
    ∀ᵐ x ∂volume, Real.sqrt (gamma (fun y => heat T f y - ∫ s in (0:ℝ)..T, heat s g y) x) ≤
      Real.sqrt (gamma (heat T f) x) + ∫ s in (0:ℝ)..T, φ s := by
  obtain ⟨nn,l⟩ := integrated_lip (p.memLp.2.integrable (by norm_num)) ht h hi
  obtain ⟨hl,b⟩ := local_lipschitz isOpen_univ l.lipschitzOnWith
  obtain ⟨a,_,e,_⟩ := heat_poisson ht (p.memLp.1.integrable (by norm_num))
  obtain ⟨u,hu⟩ := localForm_lift hl
  have d : ⇑(form.j (a-u)) =ᵐ[volume] fun y => heat T f y - ∫ s in (0:ℝ)..T, heat s g y := by
    rw [map_sub]
    exact (Lp.coeFn_sub _ _).trans (e.sub hu)
  rw [Measure.restrict_univ,Real.coe_toNNReal _ nn] at b
  filter_upwards [b,slopeD_form d,slopeD_form e,slopeD_form hu,Lp.coeFn_sub (grad a) (grad u)]
    with x bx j k m n
  have r := Real.sqrt_le_sqrt bx
  rw [gamma,m,Real.sqrt_sq_eq_abs,Real.sqrt_sq nn] at r
  rw [gamma,gamma,j,k,map_sub,n,Pi.sub_apply,Real.sqrt_sq_eq_abs,Real.sqrt_sq_eq_abs]
  exact (abs_sub _ _).trans (add_le_add_right r _)

noncomputable def peKernel : PEKernel X where
  toCutKernel := cutKernel
  LDom := generator
  Lb_LDom _ _ := generatorBound_iff.mp
  L_local _ _ p _ ho _ e := generator.locality p ho e
  Γb_meas f g := (slopeD_meas f).mul (slopeD_meas g)
  product _ _ _ _ p q _ _ := generator.product q p
  ftc _ _ p _ ht := generator.ftc p ht
  semigroup_int _ _ p _ _ ht _ h hi := semigroup_int p ht h hi

end LiYau.Interval
