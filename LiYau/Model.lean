import LiYau.ThmCiv
import LiYau.TimeChangeGen
import LiYau.BGLY
import LiYau.CompactDensity
import LiYau.WeakRegularity
import LiYau.ThmCvF
import LiYau.PositiveWeak

/-!
# Consistency check: a one-point model of the interface

All the literature fields of the formalization (the structures `EnergyStructure`, …,
`IICKernel`, the side structures `ScoreKernel`, `DKernel`, `CDKernel`, the weak-solution data
`SolClass.WeakSolData` (weak solutions = positive constants), the class of solutions `SolClass`, and the relation `TimeChange`) are
satisfied simultaneously on the one-point space `Unit` with the Dirac measure, the heat kernel
`p_t ≡ 1`, `∂ₜp ≡ 0`, `Γ ≡ 0`, `L ≡ 0`, `𝓕_loc = 𝓕 = ` all functions, regular solutions = functions
constant in time, weak solutions of `Lf = g` on `U` = `g = 0` on `U`.

This shows that the hypotheses are not contradictory (so the theorems are not vacuous). It does
not show that they hold for nontrivial Dirichlet spaces: a nontrivial geodesic space is
infinite, and no such model is constructed here. The revised paper assumes throughout that `X`
contains at least two points; the Lean statements carry this hypothesis only where the proofs use
it (`[Nontrivial X]`, or two distinct points `x₀ ≠ y₀`), and those statements are vacuous on the
one-point model. The model thus checks the joint consistency of the structure fields, not of the
fields together with the two-point assumption.
-/

open MeasureTheory Filter Topology Set Metric Function
open scoped ENNReal

namespace LiYau

namespace Model

lemma int1 (f : Unit → ℝ) : ∫ x, f x ∂(Measure.dirac ()) = f () := integral_dirac f ()

lemma lint1 (f : Unit → ℝ≥0∞) : ∫⁻ x, f x ∂(Measure.dirac ()) = f () := lintegral_dirac () f

lemma ae1 {P : Unit → Prop} : (∀ᵐ x ∂(Measure.dirac ()), P x) ↔ P () := by
  rw [ae_dirac_eq, Filter.eventually_pure]

lemma set_cases (B : Set Unit) : B = ∅ ∨ B = univ := by
  by_cases h : () ∈ B
  · right; exact eq_univ_of_forall fun x => by cases x; exact h
  · left; exact eq_empty_of_forall_notMem fun x hx => h (by cases x; exact hx)

lemma aer1 {B : Set Unit} {P : Unit → Prop} :
    (∀ᵐ x ∂(Measure.dirac ()).restrict B, P x) ↔ (() ∈ B → P ()) := by
  rcases set_cases B with rfl | rfl
  · simp
  · rw [Measure.restrict_univ, ae1]; simp

lemma cont1 (f : Unit → ℝ) : Continuous f := continuous_const.congr fun x => by cases x; rfl

instance : GeodesicSpace Unit :=
  ⟨fun x y => ⟨fun _ => (), by cases x; rfl, by cases y; rfl, fun a b => by simp⟩⟩

/-- Regular solutions and weak solutions on the one-point space. -/
noncomputable abbrev S1 : SolClass Unit where
  μ := Measure.dirac ()
  Γ := fun _ _ => 0
  Γ_nonneg := fun _ _ => le_rfl
  Sol := fun _ v vt => (∀ t y, vt t y = 0) ∧ ∀ t t' y, v t y = v t' y
  sol_mono := fun h _ => h
  sol_cont := fun {K v vt} h => by
    refine ⟨continuousOn_const.congr (f := fun _ => v 0 ()) fun q _ => ?_,
      continuousOn_const.congr (f := fun _ => (0 : ℝ)) fun q _ => h.1 _ _, fun q _ => ?_⟩
    · rcases q with ⟨t, y⟩; cases y; exact h.2 t 0 ()
    · rw [h.1]
      exact (hasDerivAt_const q.1 (v 0 q.2)).congr_of_eventuallyEq
        (Eventually.of_forall fun t => h.2 t 0 q.2)
  sol_affine := fun h a c => ⟨fun t y => by simp [h.1 t y], fun t t' y => by simp only [h.2 t t' y]⟩
  sol_add := fun h h' => ⟨fun t y => by simp [h.1 t y, h'.1 t y],
    fun t t' y => by simp only [h.2 t t' y, h'.2 t t' y]⟩
  sol_dt := fun h => ⟨fun _ _ => 0, fun _ _ => rfl, fun t t' y => by rw [h.1, h.1]⟩
  Poisson := fun U _ g => ∀ x ∈ U, g x = 0
  slice := fun h s _ _ _ x _ => h.1 s x
  Floc := fun _ _ => True
  Floc_zero := fun _ => trivial
  Floc_add := fun _ _ => trivial
  Floc_smul := fun _ _ => trivial
  Γ_meas := fun _ => measurable_const
  Γ_add_le := fun _ _ _ => ae_of_all _ fun _ => by simp
  Γ_smul := fun _ _ _ => ae_of_all _ fun _ => by simp
  sol_Floc := fun _ _ _ _ _ => trivial
  riemann := fun _ _ _ _ _ _ _ _ _ => by simp
  chain_log := fun _ _ _ _ _ _ => ae_of_all _ fun _ => by simp

/-- The kernel interface up to `IICKernel` on the one-point space. -/
noncomputable abbrev M : IICKernel Unit .unrestricted where
  μ := Measure.dirac ()
  isOpenPosMeasure := ⟨fun U _ hne => by
    obtain ⟨y, hy⟩ := hne; cases y; rw [Measure.dirac_apply_of_mem hy]; exact one_ne_zero⟩
  Floc := fun _ _ => True
  Γ := fun _ _ => 0
  Γ_nonneg := fun _ _ => le_rfl
  Floc_sUnion := fun _ _ => trivial
  lipschitz := fun _ _ => ⟨trivial, ae_of_all _ fun _ => by positivity⟩
  slope := fun _ _ _ _ _ _ _ => ⟨univ, univ_mem, by intro a _ b _; cases a; cases b; simp⟩
  p := fun _ _ _ => 1
  p' := fun _ _ _ => 0
  pos := fun _ _ _ _ => one_pos
  symm := fun _ _ _ => rfl
  cont := continuousOn_const
  cont' := continuousOn_const
  hasDerivAt := fun _ _ _ _ => hasDerivAt_const _ _
  integrable := fun _ _ _ => integrable_const _
  semigroup := fun _ _ _ _ _ _ => by simp
  sq_integrable := fun _ _ _ => integrable_const _
  measure_ball_lt_top := fun _ _ => measure_lt_top _ _
  Γb := fun _ _ _ => 0
  Γ_measurable := fun _ => measurable_const
  mass_le_one := fun _ _ _ => by simp
  mass_antitone := fun _ _ _ _ _ => by simp
  chain_log := fun _ _ _ => ae_of_all _ fun _ => by simp
  cs := fun _ _ => ae_of_all _ fun _ => by simp
  ibp := fun _ _ _ _ s _ => by
    exact (hasDerivAt_const _ _).congr_deriv (by simp)
  Ph_continuous := fun _ _ _ _ _ => continuous_const
  l2_strong := fun h _ _ => ⟨fun _ _ => Integrable.of_finite,
    tendsto_const_nhds.congr fun s => by simp⟩
  weak_deriv := fun _ _ _ _ _ => ⟨by simp, (hasDerivAt_const _ _).congr_deriv (by simp)⟩
  Γb_symm := fun _ _ _ _ => ae_of_all _ fun _ => rfl
  Γb_leibniz := fun _ _ _ _ _ _ _ _ _ => ae_of_all _ fun _ => by simp
  bridge_pair_deriv := fun _ _ _ _ _ _ _ s _ => by
    exact (hasDerivAt_const _ _).congr_deriv (by simp)
  kernel_Floc := fun _ _ _ => trivial
  ibp_kernel := fun _ _ _ _ r _ => by
    exact (hasDerivAt_const _ _).congr_deriv (by simp)
  Γb_chain := fun _ _ _ _ _ _ _ _ _ _ _ _ => ae_of_all _ fun _ => by simp
  Γb_prod_chain := fun _ _ _ _ _ _ _ _ _ _ _ _ => ae_of_all _ fun _ => by simp
  ent_pair_deriv := fun _ _ _ _ _ _ s _ => by
    exact (hasDerivAt_const _ _).congr_deriv (by simp)
  Fd := fun _ => True
  ibpF := fun _ _ _ s _ => by
    exact (hasDerivAt_const _ _).congr_deriv (by simp)
  ae_convF := fun h _ => ⟨fun n => 1 / ((n : ℝ) + 1), fun n => by positivity,
    tendsto_one_div_add_atTop_nhds_zero_nat, by rw [ae1]; simp⟩
  test_fn := fun _ _ _ _ χ k _ _ _ _ _ Δ hΔ => ⟨trivial, ae_of_all _ fun z =>
    le_trans (le_of_eq Real.sqrt_zero) (add_nonneg (Set.indicator_nonneg
      (fun _ _ => Real.sqrt_nonneg _) _) (mul_nonneg hΔ k.2))⟩
  wc_abs := fun _ _ _ => ⟨trivial, ae_of_all _ fun _ => le_rfl⟩
  wc_mul := fun _ _ _ _ _ _ => ⟨trivial, ae_of_all _ fun _ => le_trans (le_of_eq Real.sqrt_zero)
    (add_nonneg (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))
      (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)))⟩
  wc_chain := fun _ _ _ _ _ _ _ _ _ _ => ⟨trivial, ae_of_all _ fun _ =>
    mul_nonneg (sq_nonneg _) le_rfl⟩
  wc_Fd := fun _ _ _ _ => trivial
  Floc_mono := fun _ _ => trivial
  Γ_add_const := fun _ _ => rfl
  Gk := fun _ _ _ => 0
  Gk_meas := fun _ _ => measurable_const
  Gk_version := fun _ _ => ae_of_all _ fun _ => ae_of_all _ fun _ => by simp
  kernel_ucont := fun _ _ _ _ ε hε => ⟨1, one_pos, fun _ _ _ _ _ => by simp⟩
  tk_smul := fun _ _ _ => ⟨trivial, ae_of_all _ fun _ => by simp⟩
  tk_lin := fun _ _ _ _ => trivial
  tk_add_le := fun _ _ _ => ae_of_all _ fun _ => by simp
  tk_closed := fun _ _ _ _ _ _ _ _ _ => ⟨trivial, by simp⟩
  Fd_Floc := fun _ _ => trivial
  P_Fd := fun _ _ _ _ _ _ => trivial
  P_Floc_L2 := fun _ _ _ _ _ _ => trivial
  energy_P := fun _ _ _ _ _ _ => by simp
  Γb_sq := fun _ _ _ _ _ _ => ae_of_all _ fun _ => by simp
  Γb_mul := fun _ _ _ _ _ _ => ae_of_all _ fun _ => by simp
  pair_deriv := fun _ _ _ _ _ _ _ _ _ s _ => by
    exact (hasDerivAt_const _ _).congr_deriv (by simp)
  P_memLp := fun _ _ g _ _ _ => MemLp.of_bound Subsingleton.measurable.aestronglyMeasurable
    |g ()| (ae_of_all _ fun x => by cases x; simp)
  l2_cont0 := fun g _ _ _ => tendsto_const_nhds.congr fun r => by
    rw [show (fun x : Unit => ∫ y, (1 : ℝ) * g y ∂Measure.dirac () - g x) = 0 from
      funext fun x => by cases x; simp]
    simp
  l2_cont := fun g _ _ _ r0 _ => tendsto_const_nhds.congr fun r => by
    rw [show (fun x : Unit => ∫ y, (1 : ℝ) * g y ∂Measure.dirac () -
        ∫ y, (1 : ℝ) * g y ∂Measure.dirac ()) = 0 from funext fun x => by simp]
    simp
  davies_gaffney_avg := fun E F _ _ _ _ s _ D hD hEF c hc => by
    rcases set_cases E with rfl | rfl <;> rcases set_cases F with rfl | rfl
    · simp
    · have := hc () (mem_univ _); simp at this ⊢; linarith
    · simp
    · have h1 := hc () (mem_univ _)
      have h2 := hEF () (mem_univ _) () (mem_univ _)
      simp at h1 h2 ⊢
      have : D = 0 := le_antisymm h2 hD
      subst this; simpa using h1
  inner_tendsto := fun E _ _ => by
    rcases set_cases E with rfl | rfl <;> simp
  sturm := fun _ _ _ => ae_of_all _ fun _ => by simp
  pU := fun _ _ _ _ => 1
  pU_meas := fun _ _ => measurable_const
  pU_nonneg := fun _ _ _ _ => zero_le_one
  pU_le := fun _ _ _ _ _ _ => le_rfl
  Lb := fun _ K => 0 ≤ K
  duhamel := fun U _ χ _ _ _ hsupp K hK t ht => ae_of_all _ fun x hx => by
    have hxU : x ∈ U := hsupp (subset_tsupport _ (by rw [Function.mem_support, hx]; exact one_ne_zero))
    have hU : U = univ := eq_univ_of_forall fun y => by cases y; cases x; exact hxU
    subst hU
    have e : ∫ z in (univ : Set Unit), (1 : ℝ) ∂(Measure.dirac ()) = 1 := by simp
    change 1 - t * K ≤ ∫ z in (univ : Set Unit), (1 : ℝ) ∂(Measure.dirac ())
    rw [e]; have : (0 : ℝ) ≤ K := hK; nlinarith
  energy := fun _ _ _ _ _ _ f _ t _ => by
    have h0 : ∀ x z : Unit, f x - f z = 0 := fun x z => by cases x; cases z; ring
    simp
  Θ := fun u => max 0 (min 1 (2 * u - 1 / 2))
  Θ_cont := continuous_const.max (continuous_const.min (by fun_prop))
  Θ_zero := fun u hu => max_eq_left (min_le_of_right_le (by linarith))
  Θ_one := fun u hu => by
    show max 0 (min 1 (2 * u - 1 / 2)) = 1
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  Θ_range := fun u => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  aΘ := 2
  bΘ := 0
  aΘ_nonneg := by norm_num
  bΘ_nonneg := le_rfl
  avg_dom := fun ψ _ _ s hs K hK => by
    show 0 ≤ K
    exact (abs_nonneg _).trans (hK ())
  grad_avg := fun ψ _ _ M _ s hs K hK => by
    have h := hK s ⟨le_rfl, by linarith⟩
    rw [ae1] at h
    exact ae_of_all _ fun _ => h
  lap_comp := fun χ0 K1 K2 hK1 hK2 _ => by
    rw [ae1] at hK2
    have h1 : (0 : ℝ) ≤ K1 := hK1
    have h2 : (0 : ℝ) ≤ K2 := hK2
    show 0 ≤ 2 * K1 + 0 * K2
    linarith
  Γ_comp := fun χ0 _ K2 _ hK2 => by
    rw [ae1] at hK2
    have h2 : (0 : ℝ) ≤ K2 := hK2
    exact ae_of_all _ fun _ => show (0 : ℝ) ≤ 2 ^ 2 * K2 by positivity
  LDom := fun _ h => ∀ x, h x = 0
  Lb_LDom := fun χ K hK => ⟨fun _ => 0, fun _ => rfl, measurable_const,
    ae_of_all _ fun _ => by have : (0 : ℝ) ≤ K := hK; simpa using this⟩
  L_local := fun _ _ hgh _ _ _ _ => ae_of_all _ fun x => hgh x
  Γ_local := fun _ _ _ _ _ => ae_of_all _ fun _ => rfl
  Γb_meas := fun _ _ => measurable_const
  product := fun g k χ h hk hh _ _ x => by
    show χ x * k x + g x * h x + 2 * 0 = 0
    rw [hk x, hh x]; ring
  ftc := fun g h hgh T hT => ae_of_all _ fun x => by
    cases x
    simp [hgh]
  Γ_congr := fun _ _ _ => ae_of_all _ fun _ => rfl
  semigroup_int := fun g h _ _ T hT φ hφ _ => by
    have hφ' : ∀ u ∈ Ioc 0 T, 0 ≤ φ u := fun u hu => by
      have := hφ u hu; rw [ae1] at this; simpa using this
    have hI : 0 ≤ ∫ s in (0 : ℝ)..T, φ s := by
      rw [intervalIntegral.integral_of_le hT.le]
      exact setIntegral_nonneg measurableSet_Ioc hφ'
    exact ae_of_all _ fun _ => by
      show Real.sqrt 0 ≤ Real.sqrt 0 + _
      rw [Real.sqrt_zero]; linarith
  S := S1
  S_μ := rfl
  S_Γ := rfl
  Poisson_meas := fun _ _ _ _ => ⟨Subsingleton.measurable, Subsingleton.measurable⟩
  Poisson_mono := fun _ _ _ _ h _ hVU x hx => h x (hVU hx)
  Poisson_product := fun U f g hP _ χ h hh _ _ hsupp x => by
    show χ x * g x + f x * h x + 2 * 0 = 0
    by_cases hx : x ∈ U
    · rw [hP x hx, hh x]; ring
    · have : χ x = 0 := image_eq_zero_of_notMem_tsupport fun h' => hx (hsupp h')
      rw [this, hh x]; ring
  Poisson_energy := fun _ _ _ _ _ _ _ _ => by simp
  LDom_P := fun g k hk ε _ x => by
    show ∫ y, (1 : ℝ) * k y ∂(Measure.dirac ()) = 0
    simp [hk]
  approx := fun g k _ => ⟨fun n => 1 / ((n : ℝ) + 1), fun n => by positivity,
    tendsto_one_div_add_atTop_nhds_zero_nat, ae_of_all _ fun _ => tendsto_const_nhds⟩
  heat_sol := fun F _ _ K _ => ⟨fun _ _ => 0, fun _ _ => rfl, fun _ _ _ => rfl⟩
  dg_L2 := fun F _ A E _ hF D hD hAE t _ => by
    rcases set_cases A with rfl | rfl
    · simp
    · by_cases hE : () ∈ E
      · have h2 := hAE () (mem_univ _) () hE
        simp at h2
        have : D = 0 := le_antisymm h2 hD
        subst this
        simp
      · rw [ae1] at hF
        have := hF hE
        simp [this]
  kernel_sol := fun _ _ _ => ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
  logp_Floc := fun _ _ _ => trivial
  local_PHI := fun c CP _ => ⟨1, 1, one_pos, le_rfl,
    fun R0 _ _ _ s z r _ _ v vt hv _ q _ q' _ => by
      rcases q with ⟨a, ya⟩; rcases q' with ⟨b, yb⟩; cases ya; cases yb
      rw [one_mul, hv.2 a b ()]⟩
  harmonic_sol := fun U u _ _ _ K _ => ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
  Poisson_Floc := fun _ _ _ _ => trivial
  Poisson_lin := fun U f g f' g' a b hP hP' x hx => by
    show a * g x + b * g' x = 0
    rw [hP x hx, hP' x hx]; ring
  Poisson_const := fun _ _ _ _ _ => rfl
  Poisson_ae := fun _ _ _ _ _ hP _ => hP
  local_ndl := fun c CP _ => ⟨1 / 2, by norm_num, fun R0 _ _ _ s hs _ z w _ => by
    have hz : () ∈ ball z s := by cases z; exact mem_ball_self hs
    show (1 / 2 : ℝ) / (Measure.dirac () (ball z s)).toReal ≤ 1
    rw [Measure.dirac_apply_of_mem hz]; norm_num⟩
  harm_cont := fun _ _ _ _ _ _ _ U h _ _ =>
    ⟨h, (cont1 h).continuousOn, ae_of_all _ fun _ _ => rfl⟩
  pU_ck := fun U _ t r _ _ w hw y _ => by
    have hU : U = univ := eq_univ_of_forall fun z => by cases z; cases w; exact hw
    subst hU; simp
  gU := fun _ _ _ => 0
  gU_meas := fun _ _ => measurable_const
  gU_nonneg := fun _ _ _ => le_rfl
  gU_mass := fun x s T θ _ hθ hball w hw => by
    exfalso
    have hs : 0 < s := lt_of_le_of_lt dist_nonneg (mem_ball.mp hw)
    have h1 := hball x (mem_ball_self hs)
    have hU : ball x s = univ := eq_univ_of_forall fun y => by
      cases y; cases x; exact mem_ball_self hs
    rw [hU] at h1
    simp at h1; linarith
  green_op := fun x s T θ _ hθ hball f g M _ _ => by
    by_cases hs : 0 < s
    · exfalso
      have h1 := hball x (mem_ball_self hs)
      have hU : ball x s = univ := eq_univ_of_forall fun y => by
        cases y; cases x; exact mem_ball_self hs
      rw [hU] at h1
      simp at h1; linarith
    · have he : ball x s = ∅ := Metric.ball_eq_empty.2 (not_lt.1 hs)
      exact fun y hy => by simp [he] at hy
  poisson_dom := fun _ f g _ _ hP _ _ x => hP x (mem_univ x)

lemma vΓ (f : Unit → ℝ) (y : Unit) : M.toVKernel.Γ f y = 0 := rfl

lemma vp (t : ℝ) (x y : Unit) : M.toVKernel.p t x y = 1 := rfl

noncomputable abbrev MD : DKernel Unit :=
  { M.toTKernel with
    Fd_L2 := fun _ _ => ⟨Subsingleton.measurable, Integrable.of_finite⟩
    Fd_Floc := fun _ _ => trivial
    Fd_sub := fun _ _ _ _ => trivial
    Fd_P := fun _ _ _ _ => ⟨trivial, by simp⟩
    dense := fun h _ => ⟨fun _ => h, fun _ => ⟨trivial, |h ()|, fun y => by cases y; exact le_rfl⟩,
      tendsto_const_nhds.congr fun _ => by simp⟩ }

noncomputable abbrev MCD : CDKernel Unit :=
  { MD with Fd_energy := fun _ _ => by simp }

/-- The Dirac measure on the one-point space charges nonempty open sets. -/
instance : (Measure.dirac ()).IsOpenPosMeasure :=
  ⟨fun U hU hne => by
    obtain ⟨x, hx⟩ := hne
    cases x
    simp [Measure.dirac_apply' _ hU.measurableSet, hx]⟩

/-- On the model, a function continuous on an open set `O ⊆ ℝ × Unit` and a.e. equal to `c`
there is equal to `c` on `O`. -/
lemma const_of_ae {O : Set (ℝ × Unit)} (hO : IsOpen O) {v : ℝ → Unit → ℝ} {c : ℝ}
    (hvc : ContinuousOn (fun q : ℝ × Unit => v q.1 q.2) O)
    (hae : ∀ᵐ p ∂((volume : Measure ℝ).prod (Measure.dirac ())).restrict O, v p.1 p.2 = c) :
    ∀ q ∈ O, v q.1 q.2 = c := by
  intro q hq
  by_contra hne
  have hN : IsOpen (O ∩ (fun q : ℝ × Unit => v q.1 q.2) ⁻¹' {x | x ≠ c}) :=
    hvc.isOpen_inter_preimage hO isOpen_ne
  have hpos := hN.measure_pos ((volume : Measure ℝ).prod (Measure.dirac ())) ⟨q, hq, hne⟩
  rw [ae_restrict_iff' hO.measurableSet, ae_iff] at hae
  refine hpos.ne' (measure_mono_null (fun p hp => ?_) hae)
  simp only [Set.mem_ofPred_eq, not_imp]
  exact ⟨hp.1, hp.2⟩

/-- Weak solutions on the model: the positive constants. -/
noncomputable def MW : SolClass.WeakSolData S1 where
  Weak := fun _ _ _ u => ∃ c > 0, ∀ t y, u t y = c
  sol_weak := by
    intro t0 x0 R v vt hR h hpos
    have hmem : (t0, x0) ∈ cyl t0 x0 R := by
      rw [cyl]
      exact Set.mem_prod.2 ⟨Set.mem_Icc.2 ⟨sub_le_self _ (sq_nonneg R), le_rfl⟩,
        mem_closedBall_self hR.le⟩
    refine ⟨v t0 x0, hpos _ hmem, fun t y => ?_⟩
    cases y; cases x0
    exact h.2 t t0 ()
  NonnegWeak := fun _ _ _ u => ∃ c ≥ 0, ∀ t y, u t y = c
  weak_nonneg := by
    intro t0 x0 R u hu
    obtain ⟨c, hc, h⟩ := hu
    exact ⟨c, hc.le, h⟩
  nonneg_add := by
    intro t0 x0 R u c hu hc
    obtain ⟨c', hc', h⟩ := hu
    exact ⟨c' + c, by linarith, fun t y => by simp only [h t y]⟩
  version := by
    intro r0 CPH _ _ t0 x0 R _ u hu
    obtain ⟨c, hc, huc⟩ := hu
    exact ⟨u, ae_of_all _ fun _ => rfl, continuousOn_const.congr fun q _ => huc q.1 q.2,
      fun q _ => (huc q.1 q.2).symm ▸ hc⟩
  mollify := by
    intro t0 x0 R u v hu hvae hvc
    obtain ⟨c, hc, huc⟩ := hu
    have hvO := const_of_ae (isOpen_Ioo.prod isOpen_ball) hvc
      (hvae.mono fun p hp => hp.trans (huc _ _))
    refine ⟨fun _ _ _ => c, fun _ _ _ => 0, fun _ _ _ _ _ => Eventually.of_forall fun _ =>
      ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩, ?_, fun _ => measurable_const,
      fun _ => measurable_const, fun _ => (measurable_const : Measurable fun _ : ℝ × Unit => (0 : ℝ)),
      (measurable_const : Measurable fun _ : ℝ × Unit => (0 : ℝ)), fun K _ _ => ⟨?_, ?_⟩⟩
    · refine TendstoLocallyUniformlyOn.congr_right ?_ (fun q hq => (hvO q hq).symm)
      exact (Metric.tendstoUniformlyOn_iff.2 fun ε hε =>
        Eventually.of_forall fun _ x _ => by simpa using hε).tendstoLocallyUniformlyOn
    · exact (integrableOn_zero : IntegrableOn (fun _ : ℝ × Unit => (0 : ℝ)) K _)
    · simp

/-- The identity time change (`h ≡ 1`) of the model. -/
noncomputable def T1 : TimeChange M.toIIKernel M.toIIKernel where
  e := MeasurableEquiv.refl Unit
  a := 1
  b := 1
  ha := one_pos
  hab := le_rfl
  dist_lower := fun x x' => by simp
  dist_upper := fun x x' => by simp
  h := fun _ => 1
  h_meas := measurable_const
  h_lower := fun _ => le_rfl
  h_upper := fun _ => le_rfl
  μ_eq := by simp
  Γ_eq := fun f => ae_of_all _ fun x => by simp
  Floc_iff := fun U f => Iff.rfl
  harm_iff := fun U u => ⟨fun _ x _ => rfl, fun _ x _ => rfl⟩

/-- Summary: all interface structures are inhabited (on the one-point space). -/
theorem consistent :
    Nonempty (IICKernel Unit .unrestricted) ∧ Nonempty (CDKernel Unit) ∧ Nonempty (ScoreKernel Unit) ∧
    Nonempty (TimeChange M.toIIKernel M.toIIKernel) ∧
    Nonempty (SolClass.WeakSolData M.toLinkKernel.S) :=
  ⟨⟨M⟩, ⟨MCD⟩, ⟨M.toLinkKernel.toScoreKernel⟩, ⟨T1⟩, ⟨MW⟩⟩

/-- The model as a `LinkDKernel` (Theorem C(v), (vi) for every `f ∈ 𝓕`). -/
noncomputable abbrev MLD : LinkDKernel Unit := { M.toLinkKernel, MD with }

/-- The added interfaces are also inhabited: `LinkDKernel` and the representation `PosSolRep`
of positive weak solutions (vacuously, with no positive weak solution on the model). -/
theorem consistent_ext :
    Nonempty (LinkDKernel Unit) ∧ Nonempty (PosSolRep M.toHeatKernelSpace) :=
  ⟨⟨MLD⟩, ⟨⟨fun _ _ => False, fun _ _ h => h.elim⟩⟩⟩

end Model

end LiYau
