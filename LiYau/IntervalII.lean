import LiYau.IntervalBorelRules
import LiYau.IntervalNearDiagonal
import LiYau.IntervalGreenOperator
import LiYau.ThmCGeneral

/-! # The reverse implication of Theorem C on the reflecting interval -/

open MeasureTheory Set Metric
namespace LiYau.Interval

noncomputable def iiKernel : IIKernel X .borel where
  toCYKernel := cyKernel
  Poisson_Floc _ _ _ p := fun ho => p.1.floc ho
  Poisson_lin _ _ _ _ _ r s h k :=
    ⟨h.1.lin k.1 r s,(measurable_const.mul h.2.1).add (measurable_const.mul k.2.1),
      (measurable_const.mul h.2.2).add (measurable_const.mul k.2.2)⟩
  Poisson_const U _ c := ⟨Spatial.const U c,measurable_const,measurable_const⟩
  Poisson_ae _ _ _ _ _ h e := fun m => ⟨h.1.congr e,m,h.2.2⟩
  local_ndl _ _ _ := ⟨nearConstant,nearConstant_pos,fun _ _ _ _ _ hs _ => near_diagonal hs⟩
  harm_cont _ _ _ _ _ _ _ _ _ ho h := ⟨_,(h.1.floc ho).continuous_rep⟩
  pU_ck _ ho _ _ ht hr w _ y _ := killed_ck ho ht hr w y
  gU := greenKernel
  gU_meas U w := (green_meas U).comp (f := fun y : X => (w,y)) (by fun_prop)
  gU_nonneg := green_nonneg
  gU_mass _ _ _ _ hT hθ h _ hw := green_mass hT hθ h hw
  green_op := green_op

noncomputable def iicKernel : IICKernel X .borel where
  toIIKernel := iiKernel
  poisson_dom _ _ _ _ _ h _ _ := h.1.global

/-- Recover a scale-independent Li–Yau estimate from doubling, Poincaré
and Cheng–Yau via the compact branch of Theorem C. -/
theorem ly_of_geometry : ∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧ iicKernel.LY A 0 δ := by
  apply iicKernel.theoremC_scale_invariant_gen.mpr
  exact ⟨2,linkKernel.CPoinc 2 weakGradientConstant,
    cyKernel.CCY 2 weakGradientConstant (Real.exp 2162) 1 1,by norm_num,
    by have hw := weakGradientConstant_pos
       have he := cyKernel.toLinkKernel.eta2_pos (c := 2) hw.le
       have := cyKernel.cutC_nonneg 2 weakGradientConstant
       unfold CYKernel.CCY; positivity,fun R hr =>
      ⟨fun x r h _ => volume_doubling x r h,poincare_all R hr,cheng_yau_all R hr⟩⟩

end LiYau.Interval
