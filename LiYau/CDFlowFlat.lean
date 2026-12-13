import LiYau.CDFlowBochner

/-! # Li–Yau with the classical dimensional coefficient for commuting smooth flows -/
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


variable [Nonempty ι]
def plain (V : ι → Flow I X) := calculus V (fun i : Empty => i.elim)

theorem flat_CD (e : ∀ i j t s x, (V i).act t ((V j).act s x) = (V j).act s ((V i).act t x)) :
    (plain V).CD 0 1 0 (Fintype.card ι) := by
  intro f l x ν _
  have a : (plain V).iter (plain V).G f x =
      ∑ i, ∑ j, ((V i).diff ((V j).diff f) x)^2 := bochner V V e l x
  have b : (plain V).iter (plain V).Z f x = 0 := by
    have q := bochner V (fun i : Empty => i.elim) (fun _ i => i.elim) l x
    simpa using! q
  have z : (plain V).Z f f x = 0 := by simp [plain,calculus,pair]
  rw [a,b,z]
  simp only [zero_div,neg_zero,sub_zero,zero_mul,add_zero,mul_zero]
  let d := fun i => (V i).diff ((V i).diff f) x
  have p : 0 < (Fintype.card ι : ℝ) := by positivity
  apply (div_le_iff₀ p).mpr
  rw [mul_comm _ (Fintype.card ι : ℝ)]
  have q : (∑ i, d i)^2 ≤ (Fintype.card ι : ℝ) * ∑ i, (d i)^2 := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : ι => (1:ℝ)) d
  refine q.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) p.le)
  exact Finset.single_le_sum (f:=fun j => ((V i).diff ((V j).diff f) x)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

/-- The compact commutative case needs no curvature, kernel, or rank hypothesis. -/
theorem flat_LY [CompactSpace X]
    (e : ∀ i j t s x, (V i).act t ((V j).act s x) = (V j).act s ((V i).act t x))
    (l : Smooth I (Ioi 0) u) (z : ∀ t > 0, ∀ x, 0 < u t x)
    (a : ∀ t > 0, timeD u t = lap V (u t)) (i : 0 < t) (x : X) :
    pair V (log ∘ u t) (log ∘ u t) x - timeD u t x / u t x ≤
      (Fintype.card ι : ℝ) / (2*t) := by
  have j : (plain V).Commutes := commute V (fun i : Empty => i.elim) (fun _ i => i.elim)
  have q := Calculus.horizontal_bound (D:=plain V) l z a j (flat_CD V e)
    (by positivity) one_pos i x
  rw [sub_le_iff_le_add']
  simpa [FormData.IsDirichlet.Kernel.BG.coeff,FormData.IsDirichlet.Kernel.BG.errorTerm] using! q

end Flow
end
end LiYau.Curvature
