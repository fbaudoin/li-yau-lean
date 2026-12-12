import LiYau.IntervalGeneratorCore
import LiYau.IntervalAction

/-! # The survival generator on compactly supported Neumann tests -/

open MeasureTheory Set Filter Topology
namespace LiYau.Interval

variable {U : Set X} {t K ε : ℝ} {f g k : X → ℝ}

lemma kernel_good (ht : 0 < t) : KernelBound (kernel t) (∑' i, timeBound 0 t i) :=
  ⟨(kernel_continuous.comp_continuous (f := fun q : X × X => (t,q))
      (by fun_prop) (fun _ => ⟨ht,trivial⟩)).measurable,
    fun x y => (kernel_pos ht x y).le,fun x y => (le_abs_self _).trans (kernel_bound ht x y)⟩

lemma gen_heat_error (p : generatorBound f K) (cf : Continuous f) (ht : 0 < t) (x : X) :
    |heat t f x - f x| ≤ t*K := by
  have l := p.heat_lower cf ht x
  obtain ⟨g,i,_,j⟩ := generatorBound_iff.mp p
  have q : generatorBound (fun z => -1*f z) K := by
    obtain ⟨a,b,e,d,h⟩ := i.scale (-1)
    refine ⟨a,b,e,h,?_⟩
    filter_upwards [d,j] with y r s
    simpa [r] using s
  have u := q.heat_lower (continuous_const.mul cf) ht x
  change _ ≤ act (kernel t) (fun z => -1*f z) x at u
  rw [act_scale] at u
  change _ ≤ -1 * heat t f x at u
  exact abs_le.mpr ⟨by linarith,by linarith⟩

lemma survive_error (ho : IsOpen U) (hc : IsPreconnected U) (hs : tsupport f ⊆ U)
    (p : generatorBound f K) (cf : Continuous f) (hk : 0 ≤ K) (n : ℕ)
    (ht : 0 < t) (x : X) : |act (survive U n t) f x - f x| ≤ t*K := by
  have i := cf.integrable_of_hasCompactSupport (μ := volume) (HasCompactSupport.of_compactSpace _)
  induction n generalizing t x with
  | zero =>
    by_cases hx : x ∈ U
    · rw [first_action hc hs hx]
      exact gen_heat_error p cf ht x
    rw [act_outside hx,image_eq_zero_of_notMem_tsupport (fun h => hx (hs h))]
    simpa using mul_nonneg ht.le hk
  | succ n ih =>
    have h := half_pos ht
    let A := survive U n (t/2)
    have a : KernelBound A _ := survive_good ho n h
    change |act (conv A A) f x - f x| ≤ _
    rw [a.act_comp a i]
    have b := a.contraction x (survive_mass ho n h x)
      (f := fun y => act A f y - f y) (ih h)
    rw [a.act_sub (a.act_integrable i) i] at b
    exact (abs_sub_le _ (act A f x) _).trans
      ((add_le_add b (ih h x)).trans (by linarith))

lemma heat_taylor (p : generator f g) (cf : Continuous f) (cg : Continuous g)
    (q : generatorBound k K) (ck : Continuous k) (hk : 0 ≤ K)
    (e : ∀ x, |g x - k x| ≤ ε) (ht : 0 < t) (x : X) :
    |heat t f x - f x - t*k x| ≤ t*(ε+t*K) := by
  have i {u : X → ℝ} (c : Continuous u) :=
    c.integrable_of_hasCompactSupport (μ := volume) (HasCompactSupport.of_compactSpace _)
  let v := fun x => |heat t f x - f x - t*k x|
  have cv : Continuous v :=
    (((heat_continuous ht (i cf)).sub cf).sub (continuous_const.mul ck)).abs
  suffices v =ᵐ[volume] (fun y => min (v y) (t*(ε+t*K))) by
    have d := (Continuous.ae_eq_iff_eq volume cv (cv.min continuous_const)).mp this
    exact min_eq_left_iff.mp (congrFun d x).symm
  filter_upwards [p.ftc ht,heat_time_ae (i cg) ht] with y ey iy
  apply (min_eq_left _).symm
  have b : ∀ r ∈ uIoc 0 t, ‖heat r g y - k y‖ ≤ ε+t*K := by
    rw [uIoc_of_le ht.le]
    intro r hr
    have d := (kernel_good hr.1).contraction y (kernel_mass hr.1 y).le
      (f := fun z => g z - k z) e
    rw [(kernel_good hr.1).act_sub (i cg) (i ck)] at d
    rw [Real.norm_eq_abs]
    apply (abs_sub_le _ (heat r k y) _).trans
    exact add_le_add d ((gen_heat_error q ck hr.1 y).trans
      (mul_le_mul_of_nonneg_right hr.2 hk))
  have a := intervalIntegral.norm_integral_le_of_norm_le_const b
  rw [intervalIntegral.integral_sub iy intervalIntegrable_const,intervalIntegral.integral_const,
    sub_zero,smul_eq_mul,abs_of_pos ht,Real.norm_eq_abs,mul_comm (ε+t*K)] at a
  unfold v
  rw [ey,sub_sub_cancel]
  exact a


lemma survive_taylor (ho : IsOpen U) (hc : IsPreconnected U) (hs : tsupport f ⊆ U)
    (p : generator f g) (cf : Continuous f) (cg : Continuous g)
    (q : generatorBound k K) (ck : Continuous k) (hk : 0 ≤ K) (sk : tsupport k ⊆ U)
    (e : ∀ x, |g x - k x| ≤ ε) (n : ℕ) (ht : 0 < t) (x : X) :
    |act (survive U n t) f x - f x - t*k x| ≤ t*(ε+t*K) := by
  have i := cf.integrable_of_hasCompactSupport (μ := volume) (HasCompactSupport.of_compactSpace _)
  have j := ck.integrable_of_hasCompactSupport (μ := volume) (HasCompactSupport.of_compactSpace _)
  induction n generalizing t x with
  | zero =>
    by_cases hx : x ∈ U
    · rw [first_action hc hs hx]
      exact heat_taylor p cf cg q ck hk e ht x
    have pe := (abs_nonneg _).trans (e x)
    rw [act_outside hx,image_eq_zero_of_notMem_tsupport (fun h => hx (hs h)),
      image_eq_zero_of_notMem_tsupport (fun h => hx (sk h))]
    simp only [sub_zero,mul_zero,abs_zero]
    positivity
  | succ n ih =>
    have h := half_pos ht
    let A := survive U n (t/2)
    have a : KernelBound A _ := survive_good ho n h
    change |act (conv A A) f x - f x - t*k x| ≤ _
    rw [a.act_comp a i]
    have b := a.contraction x (survive_mass ho n h x)
      (f := fun y => act A f y - f y - t/2*k y) (ih h)
    erw [a.act_sub ((a.act_integrable i).sub i) (j.const_mul (t/2)),act_scale] at b
    erw [a.act_sub (a.act_integrable i) i] at b
    have u : |act A k x - k x| ≤ t/2*K := survive_error ho hc sk q ck hk n h x
    have v : |act A f x - f x - t/2*k x| ≤ t/2*(ε+t/2*K) := ih h x
    obtain ⟨l,r⟩ := abs_le.mp u
    rw [abs_le] at b v ⊢
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left l h.le,
      mul_le_mul_of_nonneg_left r h.le,mul_nonneg (sq_nonneg t) hk]


theorem killed_action_error (ho : IsOpen U) (hc : IsPreconnected U) (hs : tsupport f ⊆ U)
    (p : generatorBound f K) (cf : Continuous f) (hk : 0 ≤ K) (ht : 0 < t) (x : X) :
    |act (killed U t) f x - f x| ≤ t*K :=
  le_of_tendsto' (((act_survive_limit ho ht (cf.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)) x).sub_const (f x)).abs)
    fun n => survive_error ho hc hs p cf hk n ht x

/-- Uniform right derivative at zero of the killed action. -/
theorem killed_generator (ho : IsOpen U) (hc : IsPreconnected U) (hs : tsupport f ⊆ U)
    (p : generator f g) (cf : Continuous f) (cg : Continuous g) (he : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x, |(act (killed U t) f x - f x)/t - g x| ≤ ε := by
  obtain ⟨k,hk,sk,e⟩ := core_dense_on cg ho ((p.support cg).trans hs)
    (show 0 < ε/3 by positivity)
  obtain ⟨K,hK,q⟩ := hk.bound
  have b : Tendsto (fun t : ℝ => t*K) (𝓝[>] 0) (𝓝 0) := by
    simpa using (show Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) from
      nhdsWithin_le_nhds).mul_const K
  filter_upwards [self_mem_nhdsWithin,b.eventually (gt_mem_nhds (show 0 < ε/3 by positivity))]
    with t ht ht' x
  change 0 < t at ht
  change t*K < ε/3 at ht'
  have l := act_survive_limit ho ht (cf.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)) x
  have d := le_of_tendsto' (((l.sub_const (f x)).sub_const (t*k x)).abs) fun n =>
    survive_taylor ho hc hs p cf cg q hk.1 hK sk
      (fun z => by rw [abs_sub_comm]; exact (e z).le) n ht x
  apply (abs_sub_le _ (k x) _).trans
  have a : |(act (killed U t) f x - f x)/t - k x| ≤ ε/3+t*K := by
    rw [div_sub' ht.ne',abs_div,abs_of_pos ht,div_le_iff₀ ht,mul_comm (ε/3+t*K)]
    exact d
  linarith [e x]

end LiYau.Interval
