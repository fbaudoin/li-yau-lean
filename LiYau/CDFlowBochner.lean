import LiYau.CDFlowCommute

/-! # Bochner identity for commuting smooth actions -/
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


theorem square_second (P : Flow I X) (l : CMDiff ∞ f) (x : X) :
    P.diff (P.diff (fun z => f z * f z)) x =
      2 * (P.diff f x)^2 + 2*f x * P.diff (P.diff f) x := by
  rw [P.square_diff l]
  have e := (((P.at_zero l x).const_mul 2).fun_mul (P.at_zero (P.regular l) x)).deriv
  simp only [P.zero] at e
  exact e.trans (by ring)

theorem second_pair (P : Flow I X) (l : CMDiff ∞ f) (x : X) :
    P.diff (P.diff (pair V f f)) x =
    ∑ i, (2 * (P.diff ((V i).diff f) x)^2 +
      2 * (V i).diff f x * P.diff (P.diff ((V i).diff f)) x) := by
  let z := fun i y => (V i).diff f y * (V i).diff f y
  have a (i) : CMDiff ∞ (z i) := ((V i).regular l).mul ((V i).regular l)
  unfold pair
  rw [P.sum_diff a,P.sum_diff (g:=fun i => P.diff (z i)) (fun i => P.regular (a i))]
  exact Finset.sum_congr rfl fun i _ => square_second P ((V i).regular l) x

theorem bochner (W : ζ → Flow I X)
    (e : ∀ i j t s x, (V i).act t ((W j).act s x) = (W j).act s ((V i).act t x))
    (l : CMDiff ∞ f) (x : X) :
    (calculus V W).iter (pair W) f x =
      ∑ i, ∑ j, ((V i).diff ((W j).diff f) x)^2 := by
  have a (i j) : (V i).diff ((V i).diff ((W j).diff f)) =
      (W j).diff ((V i).diff ((V i).diff f)) := by
    rw [commute_diff _ _ (e i j) l,commute_diff _ _ (e i j) ((V i).regular l)]
  have b (j) : (W j).diff (lap V f) =
      fun x => ∑ i, (W j).diff ((V i).diff ((V i).diff f)) x :=
    (W j).sum_diff (g:=fun i => (V i).diff ((V i).diff f))
      fun i => (V i).regular ((V i).regular l)
  change (∑ i, (V i).diff ((V i).diff (pair W f f)) x)/2 -
    (∑ j, (W j).diff f x * (W j).diff (lap V f) x) = _
  simp only [second_pair _ _ l,b,Finset.mul_sum]
  rw [Finset.sum_comm (f:=fun j i => (W j).diff f x * (W j).diff ((V i).diff ((V i).diff f)) x),
    Finset.sum_div,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_div,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [a]
  ring

end Flow
end
end LiYau.Curvature
