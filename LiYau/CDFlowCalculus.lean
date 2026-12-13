import LiYau.CDFlowFamily
import LiYau.CDFlowLog
import LiYau.CDPositive

/-! # The diffusion calculus of a sum of squares along smooth flows -/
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


omit [IsManifold I ∞ X] in
theorem pair_add {w : Fn} (a : CMDiff ∞ v) (b : CMDiff ∞ w) :
    pair V f (v+w) = pair V f v + pair V f w := by
  ext x
  simp only [pair,Flow.add_diff _ a b,Pi.add_apply,mul_add,Finset.sum_add_distrib]

omit [IsManifold I ∞ X] in
theorem pair_nonneg (f : Fn) (x : X) : 0 ≤ pair V f f x :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

def calculus (W : ζ → Flow I X) : Calculus I X where
  L := lap V
  G := pair V
  Z := pair W
  L_add := by
    intro f g a b
    ext x
    simp only [lap,Pi.add_apply,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [(V i).add_diff a b,(V i).add_diff ((V i).regular a) ((V i).regular b)]
    rfl
  L_scale := by
    intro r f a
    ext x
    simp only [lap,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [(V i).scale_diff a,(V i).scale_diff ((V i).regular a)]
    rfl
  G_add := fun _ a b => pair_add V a b
  G_scale := by
    intro r f g _ b
    ext x
    simp only [pair,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [(V i).scale_diff b,Pi.smul_apply,smul_eq_mul,mul_left_comm]
  Z_add := fun _ a b => pair_add W a b
  G_nonneg := fun _ => pair_nonneg V _
  Z_nonneg := fun _ => pair_nonneg W _
  log_rule := by
    intro f a b x
    unfold lap pair
    rw [← Finset.sum_add_distrib,Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => (V i).log_second a b x
  L_smooth := lap_smooth V
  G_smooth := fun _ => pair_smooth V
  Z_smooth := fun _ => pair_smooth W
  L_time := fun o l _ i => lap_time V o l i
  G_time := fun o l _ i => pair_time V o l i
  Z_time := fun o l _ i => pair_time W o l i
  maximum := by
    intro f g a _ x m
    exact ⟨Finset.sum_nonpos fun i _ => ((V i).maximum a m).2,
      Finset.sum_eq_zero fun i _ => by rw [((V i).maximum a m).1,mul_zero]⟩

/-- All the operators in the hypothesis and conclusion use ordinary derivatives of the actions. -/
theorem estimate [CompactSpace X] (W : ζ → Flow I X) (j : (calculus V W).Commutes)
    (cd : (calculus V W).CD R ρ κ N) (n : 0 < N) (y : 0 < ρ)
    (l : Smooth I (Ioi 0) u) (z : ∀ t > 0, ∀ x, 0 < u t x)
    (e : ∀ t > 0, timeD u t = lap V (u t)) (i : 0 < t) (x : X) :
    let b := 1 + 3*κ/(2*ρ)
    let f := log ∘ u t
    pair V f f x + (2*ρ/3)*t * pair W f f x ≤
      FormData.IsDirichlet.Kernel.BG.coeff b R t * (timeD u t x / u t x) +
        FormData.IsDirichlet.Kernel.BG.errorTerm b N R t :=
  Calculus.positive (D:=calculus V W) l z e j cd n y i x

end Flow
end
end LiYau.Curvature
