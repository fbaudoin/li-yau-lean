import LiYau.CDCalculus
import LiYau.IntervalMaximum

/-! # Spatial derivatives along smooth one-parameter actions -/
open Set Filter Topology Real
open scoped Manifold ContDiff
namespace LiYau.Curvature
noncomputable section
variable {X : Type*} [MetricSpace X]
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [ChartedSpace H X]
  [IsManifold I ∞ X]
local notation "Fn" => X → ℝ
variable {J : Set ℝ} {u g : ℝ → X → ℝ} {s t a b N R c κ ρ : ℝ} {x : X}

variable {f v : X → ℝ}
set_option backward.isDefEq.respectTransparency false


structure Flow (I : ModelWithCorners ℝ E H) (X : Type*) [MetricSpace X] [ChartedSpace H X] where
  act : ℝ → X → X
  zero : ∀ x, act 0 x = x
  add : ∀ r s x, act (r+s) x = act r (act s x)
  smooth : ContMDiff (𝓘(ℝ,ℝ).prod I) I ∞ act.uncurry

namespace Flow
variable (V : Flow I X)

def diff (f : X → ℝ) (x : X) := deriv (fun s => f (V.act s x)) 0

omit [IsManifold I ∞ X] in
theorem has (c : CMDiff ∞ f) (s : ℝ) (x : X) :
    HasDerivAt (fun r => f (V.act r x)) (V.diff f (V.act s x)) s := by
  have j := timeD_has (f:=fun r y => f (V.act r y)) (t:=0) (x:=V.act s x)
    ((c.comp V.smooth) _)
  have k := j.scomp_of_eq s ((hasDerivAt_id' s).sub_const s) (sub_self s).symm
  simpa [Function.comp_def,← V.add,timeD,diff] using k

omit [IsManifold I ∞ X] in
theorem at_zero (c : CMDiff ∞ f) (x : X) :
    HasDerivAt (fun r => f (V.act r x)) (V.diff f x) 0 := by
  simpa [V.zero] using V.has c 0 x

theorem regular (c : CMDiff ∞ f) : CMDiff ∞ (V.diff f) := by
  intro x
  have j := timeD_smooth (f:=fun r y => f (V.act r y)) (t:=0) (x:=x) ((c.comp V.smooth) _)
  exact j.comp x (contMDiffAt_const.prodMk contMDiffAt_id)

theorem maximum (c : CMDiff ∞ f) (m : ∀ y, f y ≤ f x) :
    V.diff f x = 0 ∧ V.diff (V.diff f) x ≤ 0 := by
  have j : IsLocalMax (fun s => f (V.act s x)) 0 := by
    filter_upwards with s
    simpa [V.zero] using m (V.act s x)
  have l := Interval.second_max j (Eventually.of_forall fun s => V.has c s x)
    (V.at_zero (V.regular c) x)
  simpa [V.zero] using l

theorem joint (j : Smooth I J u) : Smooth I J (fun t => V.diff (u t)) := by
  intro t i x
  let w := fun r (z : ℝ × X) => u z.1 (V.act r z.2)
  have l : ContMDiffAt (𝓘(ℝ,ℝ).prod (𝓘(ℝ,ℝ).prod I)) 𝓘(ℝ,ℝ) ∞ w.uncurry (0,t,x) := by
    refine (j t i (V.act 0 x)).comp (f:=fun z : ℝ × ℝ × X =>
      (z.2.1,V.act z.1 z.2.2)) (0,t,x) ?_
    exact (contMDiffAt_fst.comp _ contMDiffAt_snd).prodMk ((V.smooth _).comp _
      (contMDiffAt_fst.prodMk (contMDiffAt_snd.comp _ contMDiffAt_snd)))
  exact (timeD_smooth (f:=w) l).comp (t,x) (contMDiffAt_const.prodMk contMDiffAt_id)
end Flow

end
end LiYau.Curvature
