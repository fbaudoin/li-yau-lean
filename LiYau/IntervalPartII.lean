import LiYau.IntervalPartPoisson
import LiYau.IntervalII

/-! # Theorem C with the Dirichlet part semigroup on the reflecting interval -/

open MeasureTheory Set Metric
namespace LiYau.Interval

theorem partGreen_op {U : Set X} (ho : IsOpen U) (hp : U ≠ univ) (f g : X → ℝ) (M : ℝ)
    (p : borelClass.Poisson U f g) (b : ∀ y ∈ U, |g y| ≤ M) :
    borelClass.Poisson U (fun w => ∫ y in U, partGreen U w y * g y) (fun y => -g y) := by
  obtain ⟨a,u,e,l,_,q⟩ := partGreen_local ho hp p.2.2 b
  refine ⟨?_,(((partGreen_meas U).mul (p.2.2.comp measurable_snd)).stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict U)).measurable,p.2.2.neg⟩
  intro V hv hs
  obtain ⟨_,d,_,hd,_⟩ := p.1 V hv hs
  have d' : Matches V ((-1:ℝ) • d) (fun y => -g y) := by simpa using hd.smul (-1)
  obtain ⟨r,c,h0,h1,k⟩ := q.flux ho hv hs
  refine ⟨a,_,ae_restrict_of_ae e,d',r,c,h0,h1,?_⟩
  unfold Matches at d'
  filter_upwards [k,d',ae_restrict_of_ae l,ae_restrict_of_ae (Lp.coeFn_neg u),
    ae_restrict_mem hv.measurableSet] with x i j m n hx
  refine ⟨i.1,?_⟩
  rw [i.2,n,Pi.neg_apply,m,indicator_of_mem (hs (subset_closure hx)),j]

noncomputable def partCYKernel : CYKernel X :=
  { cyKernel with toPIKernel := partPiKernel }

noncomputable def partIIKernel : IIKernel X .borel where
  toCYKernel := partCYKernel
  Poisson_Floc := iiKernel.Poisson_Floc
  Poisson_lin := iiKernel.Poisson_lin
  Poisson_const := iiKernel.Poisson_const
  Poisson_ae := iiKernel.Poisson_ae
  local_ndl := iiKernel.local_ndl
  harm_cont := iiKernel.harm_cont
  pU_ck _ ho _ _ ht hr w _ y _ := part_ck ho ht hr w y
  gU := partGreen
  gU_meas U w := (partGreen_meas U).comp (f := fun y : X => (w,y)) (by fun_prop)
  gU_nonneg := partGreen_nonneg
  gU_mass _ _ _ _ hT hθ h w _ := partGreen_mass isOpen_ball (proper_of_part_decay hT hθ h) w
  green_op _ _ _ _ hT hθ h := partGreen_op isOpen_ball (proper_of_part_decay hT hθ h)

noncomputable def partIICKernel : IICKernel X .borel where
  toIIKernel := partIIKernel
  poisson_dom := iicKernel.poisson_dom

theorem part_ly_of_geometry : ∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧ partIICKernel.LY A 0 δ := by
  apply partIICKernel.theoremC_scale_invariant_gen.mpr
  exact ⟨2,linkKernel.CPoinc 2 weakGradientConstant,
    cyKernel.CCY 2 weakGradientConstant (Real.exp 2162) 1 1,by norm_num,
    by have hw := weakGradientConstant_pos
       have he := cyKernel.toLinkKernel.eta2_pos (c := 2) hw.le
       have := cyKernel.cutC_nonneg 2 weakGradientConstant
       unfold CYKernel.CCY; positivity,fun R hr =>
      ⟨fun x r h _ => volume_doubling x r h,poincare_all R hr,cheng_yau_all R hr⟩⟩

end LiYau.Interval
