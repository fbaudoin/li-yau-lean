import LiYau.Model
import LiYau.FormKernelContinuity
import LiYau.FormIdentity

/-! # The complete zero form on the Dirac probability space -/

open MeasureTheory Set Metric Filter Topology

namespace LiYau.Model

noncomputable def D1 : FormData (Measure.dirac ()) ℝ where
  j := Lp.constL 2 _ ℝ
  energy := 0

@[simp] lemma eval_one (a : ℝ) (x : Unit) : D1.j a x = a := by
  cases x
  exact ae1.mp (Lp.coeFn_const 2 (Measure.dirac ()) a)

theorem dirichlet_one : D1.IsDirichlet where
  injective := fun a b h => by simpa using congrArg (fun f : Lp ℝ 2 (Measure.dirac ()) => f ()) h
  dense := Function.Surjective.denseRange fun f => by
    refine ⟨f (),Lp.ext ?_⟩
    exact ae1.mpr (eval_one _ _)
  symm := fun _ _ => rfl
  nonneg := fun _ => le_rfl
  graph := fun a => by
    change ‖a‖^2 = ‖Lp.const 2 (Measure.dirac ()) a‖^2 + 0
    rw [Lp.norm_const _ _ _ (by norm_num)]
    simp
  markov := fun a => ⟨min 1 (max 0 a),ae1.mpr (by simp),le_rfl⟩
  core := fun a => subset_closure ⟨_,cont1 (D1.j a),HasCompactSupport.of_compactSpace _,EventuallyEq.rfl⟩
  uniform := fun g hg hk ε hε =>
    ⟨g (),g,hg,hk,ae1.mpr (eval_one _ _),fun x => by simpa using hε⟩
  stronglyLocal := fun _ _ _ _ _ _ _ => rfl

theorem compatible_one : FormData.Compatible M.toEnergyStructure D1 := by
  constructor
  · intro a f _
    exact ⟨trivial,integrable_const _,(int1 (fun _ => 0)).symm⟩
  · exact fun f _ _ _ => ⟨f (),ae1.mpr (eval_one _ _)⟩

lemma test_one {U : Set Unit} (h : () ∈ U) : D1.Test U 1 :=
  ⟨{()},isCompact_singleton,singleton_subset_iff.mpr h,ae1.mpr (by simp)⟩

theorem poisson_one : D1.AcceptsPoisson S1 := by
  intro o r hr a b h x hx
  cases x
  have hh := h 1 (test_one hx)
  rw [D1.mass_eq,int1,eval_one,eval_one,mul_one] at hh
  change b + 0 = 0 at hh
  rw [add_zero] at hh
  exact (eval_one b ()).trans hh

end LiYau.Model
