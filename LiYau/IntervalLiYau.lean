import LiYau.IntervalEntropy

/-! # The scale-invariant Li–Yau inequality on the Neumann interval

Each reflected Gaussian satisfies the same two-time comparison. Summing
before taking logarithms avoids differentiating the image expansion.
-/

open Real MeasureTheory Set Filter Topology

namespace LiYau.Interval

instance geodesic : GeodesicSpace X where
  exists_curve x y := by
    refine ⟨fun r => projIcc 0 1 zero_le_one ((x:ℝ) + r * ((y:ℝ)-x)), ?_, ?_, ?_⟩
    · simp [projIcc_of_mem _ x.property]
    · simp [projIcc_of_mem _ y.property]
    intro a b
    refine ((LipschitzWith.projIcc (zero_le_one (α := ℝ))).dist_le_mul _ _).trans ?_
    change (↑(1 : NNReal) : ℝ) * _ ≤ dist (x:ℝ) (y:ℝ) * _
    rw [NNReal.coe_one,one_mul,Real.dist_eq,Real.dist_eq,← abs_mul]
    apply le_of_eq
    rw [← abs_neg ((x:ℝ) + a * _ - _)]
    congr 1
    ring

variable {s t : ℝ}

private lemma gaussian_comparison (hs : 0 < s) (hst : s < t) (u v : ℝ) :
    -u^2 / s ≤ -v^2 / t + (u-v)^2 / (t-s) := by
  have ht := hs.trans hst
  have hd := sub_pos.mpr hst
  field_simp
  nlinarith only [sq_nonneg (t*u-s*v)]

theorem image_harnack (hs : 0 < s) (hst : s < t) (u v : ℝ) :
    imageSum s u ≤ imageSum t v * exp (harnackGap (1/2) 0 1 s t (u-v)) := by
  have ht := hs.trans hst
  let c := exp ((u-v)^2 / (4*(t-s)))
  have he : ∀ n : ℤ, imageTerm s u n ≤ imageTerm t v n * c := by
    intro n
    unfold imageTerm c
    rw [← exp_add,exp_le_exp]
    convert gaussian_comparison hs hst ((n:ℝ)+u/2) ((n:ℝ)+v/2) using 1
    have := sub_pos.mpr hst
    field_simp
    ring
  have h := (image_summable hs u).tsum_le_tsum he ((image_summable ht v).mul_right c)
  rw [tsum_mul_right] at h
  have hg : exp (harnackGap (1/2) 0 1 s t (u-v)) = √(t/s) * c := by
    rw [harnackGap,zero_mul,zero_div,add_zero,one_mul,div_one,exp_add,
      show 1 / 2 * log (t/s) = log √(t/s) by rw [log_sqrt (by positivity)]; ring,
      exp_log (by positivity)]
  unfold imageSum
  refine (mul_le_mul_of_nonneg_left h (show 0 ≤ 1 / (2 * √(π*s)) by positivity)).trans ?_
  rw [hg,sqrt_div ht.le,sqrt_mul pi_pos.le,sqrt_mul pi_pos.le]
  apply le_of_eq
  field_simp

theorem kernel_harnack (hs : 0 < s) (hst : s < t) (z x y : X) :
    log (kernel s z x) ≤ log (kernel t z y) + harnackGap (1/2) 0 1 s t (dist x y) := by
  rw [log_le_iff_le_exp (kernel_pos hs z x),exp_add,exp_log (kernel_pos (hs.trans hst) z y),
    kernel_images hs,kernel_images (hs.trans hst),add_mul]
  have hd : dist x y ^ 2 = ((x:ℝ)-y)^2 := by
    change dist (x:ℝ) (y:ℝ) ^ 2 = _
    rw [Real.dist_eq,sq_abs]
  have h (u v : ℝ) (e : (u-v)^2 = ((x:ℝ)-y)^2) :
      imageSum s u ≤ imageSum t v * exp (harnackGap (1/2) 0 1 s t (dist x y)) := by
    simpa only [harnackGap,e,hd] using image_harnack hs hst u v
  exact add_le_add (h _ _ (by ring)) (h _ _ (by ring))

/-- Definition def:LY with the Euclidean one-dimensional parameters. -/
theorem li_yau : heatKernelSpace.LY (1/2) 0 1 :=
  (heatKernelSpace.LY_iff_kernel_harnack zero_lt_one).mpr
    fun z x y _ _ hs hst => kernel_harnack hs hst z x y

/-- The classical spatial derivative version holds everywhere, including at the
two reflecting endpoints, by continuity and full support. -/
theorem li_yau_pointwise (ht : 0 < t) (x y : X) :
    (deriv (fun z => log (row t x z)) y)^2 ≤
      deriv (fun r => log (kernel r x y)) t + 1 / (2*t) := by
  have hn : ∀ z, kernel t x z ≠ 0 := fun z => (kernel_pos ht x z).ne'
  have hc : Continuous (fun z : X => rowFlux t x z) :=
    (continuous_iff_continuousAt.mpr fun z => (rowFlux_deriv ht x z).continuousAt).comp
      continuous_subtypeVal
  have h := (li_yau t ht x).2
  change ∀ᵐ z ∂volume, gamma (fun w => log (kernel t x w)) z ≤
    1 * (timeSeries 1 t x z / kernel t x z) + 0 + 1 / 2 / t at h
  have he : ∀ᵐ z ∂volume, 0 ≤ timeSeries 1 t x z / kernel t x z + 1 / (2*t) -
      (rowFlux t x z / kernel t x z)^2 := by
    filter_upwards [h,(log_kernel_slope ht x).2] with z hz hd
    rw [gamma,hd,one_mul,add_zero,show (1:ℝ) / 2 / t = 1 / (2*t) by ring] at hz
    exact sub_nonneg.mpr hz
  have c := (((timeSeries_slice 1 ht x).div (kernel_slice ht x) hn).add
    (continuous_const (y := 1 / (2*t)))).sub ((hc.div (kernel_slice ht x) hn).pow 2)
  rw [((row_deriv ht x y).log (hn y)).deriv,((kernel_hasDerivAt ht x y).log (hn y)).deriv]
  exact sub_nonneg.mp (nonneg_of_ae_nonneg volume c he y)

/-- Both endpoint limits of Lemma bridge (b), for every continuous test. -/
theorem bridge_limits {φ : X → ℝ} (hc : Continuous φ) (ht : 0 < t) (x y : X) :
    Tendsto (fun r => ∫ z, φ z * (kernel r x z * kernel (t-r) y z)) (𝓝[>] 0)
      (𝓝 (φ x * kernel t x y)) ∧
    Tendsto (fun r => ∫ z, φ z * (kernel r x z * kernel (t-r) y z)) (𝓝[<] t)
      (𝓝 (φ y * kernel t x y)) := by
  have hs := HasCompactSupport.of_compactSpace φ
  exact ⟨bridgeKernel.bridge_tendsto_zero (by norm_num : (0:ℝ) < 1/2) le_rfl zero_lt_one
    li_yau hc hs ht x y,bridgeKernel.bridge_tendsto_t (by norm_num : (0:ℝ) < 1/2)
      le_rfl zero_lt_one li_yau hc hs ht x y⟩

end LiYau.Interval
