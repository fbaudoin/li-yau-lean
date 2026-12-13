import LiYau.CDFlowCalculus

/-! # Commutation of horizontal and vertical squares from commuting actions -/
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


variable (P Q : Flow I X)
omit [IsManifold I ∞ X] in
theorem commute_diff (e : ∀ t s x, P.act t (Q.act s x) = Q.act s (P.act t x))
    (l : CMDiff ∞ f) : P.diff (Q.diff f) = Q.diff (P.diff f) := by
  let u := fun t x => f (P.act t x)
  have a : Smooth I univ u := fun _ _ _ => (l.comp P.smooth) _
  ext x
  have y := (Q.time a isOpen_univ (mem_univ 0) x).deriv
  have j : (fun s => Q.diff (u s) x) = fun s => Q.diff f (P.act s x) := by
    funext s
    simp only [u,diff,e]
  rw [j] at y
  exact y

omit [IsManifold I ∞ X] in
theorem sum_diff {g : ι → X → ℝ} (l : ∀ i, CMDiff ∞ (g i)) :
    P.diff (fun x => ∑ i, g i x) = fun x => ∑ i, P.diff (g i) x := by
  ext x
  exact (HasDerivAt.fun_sum (u:=Finset.univ) fun i _ => P.at_zero (l i) x).deriv

omit [IsManifold I ∞ X] in
theorem square_diff (l : CMDiff ∞ f) :
    P.diff (fun x => f x * f x) = fun x => 2 * f x * P.diff f x := by
  ext x
  have b := P.at_zero l x
  have e := (b.fun_mul b).deriv
  simp only [P.zero] at e
  exact e.trans (by ring)

theorem diff_pair (l : CMDiff ∞ f) :
    P.diff (pair V f f) = fun x => ∑ i, 2 * (V i).diff f x * P.diff ((V i).diff f) x := by
  unfold pair
  rw [P.sum_diff (g:=fun i x => (V i).diff f x * (V i).diff f x)
    (fun i => ((V i).regular l).mul ((V i).regular l))]
  simp only [square_diff _ (Flow.regular _ l)]

theorem commute (W : ζ → Flow I X)
    (e : ∀ i j t s x, (V i).act t ((W j).act s x) = (W j).act s ((V i).act t x)) :
    (calculus V W).Commutes := by
  intro f l
  ext x
  change (∑ i, (V i).diff f x * (V i).diff (pair W f f) x) =
    ∑ j, (W j).diff f x * (W j).diff (pair V f f) x
  simp only [diff_pair _ _ l,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  rw [commute_diff _ _ (e i j) l]
  ring

end Flow
end
end LiYau.Curvature
