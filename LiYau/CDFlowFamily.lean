import LiYau.CDFlowTime

/-! # Smooth parameter calculus for finite families of flows -/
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

namespace Flow
variable {ι ζ : Type*} [Fintype ι] [Fintype ζ] (V : ι → Flow I X)


def lap (f : Fn) (x : X) := ∑ i, (V i).diff ((V i).diff f) x
def pair (f v : Fn) (x : X) := ∑ i, (V i).diff f x * (V i).diff v x

theorem lap_smooth (l : CMDiff ∞ f) : CMDiff ∞ (lap V f) := by
  exact contMDiff_finsetSum (f:=fun i => (V i).diff ((V i).diff f))
    fun i _ => (V i).regular ((V i).regular l)

theorem pair_smooth (l : Smooth I J u) :
    Smooth I J (fun t => pair V (u t) (u t)) := by
  intro t i x
  exact contMDiffAt_finsetSum (f:=fun j (z : ℝ × X) => (V j).diff (u z.1) z.2 * (V j).diff (u z.1) z.2)
    fun j _ => ((V j).joint l t i x).mul ((V j).joint l t i x)

theorem lap_time (o : IsOpen J) (l : Smooth I J u) (i : t ∈ J) (x : X) :
    HasDerivAt (fun s => lap V (u s) x) (lap V (timeD u t) x) t := by
  unfold lap
  apply HasDerivAt.fun_sum
  intro j _
  have a : timeD (fun r => (V j).diff (u r)) t = (V j).diff (timeD u t) :=
    funext fun y => ((V j).time l o i y).deriv
  rw [← a]
  exact (V j).time ((V j).joint l) o i x

omit [IsManifold I ∞ X] in
theorem pair_time (o : IsOpen J) (l : Smooth I J u) (i : t ∈ J) (x : X) :
    HasDerivAt (fun s => pair V (u s) (u s) x) (2*pair V (u t) (timeD u t) x) t := by
  unfold pair
  rw [Finset.mul_sum]
  apply HasDerivAt.fun_sum
  intro j _
  have e := (V j).time l o i x
  exact (e.mul e).congr_deriv (by ring)

end Flow
end
end LiYau.Curvature
