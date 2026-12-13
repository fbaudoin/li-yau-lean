import LiYau.VaryingQuadratic

/-! # Order-three cancellation for the free quadratic model -/
open Set Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
namespace LiYau.Varying
open LiYau.VectorForm
noncomputable section
variable {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  {V : ι → VectorForm.Field 𝓘(ℝ,F) F}
  {U : ι → VectorForm.Field 𝓘(ℝ,E) E}
  {Y : F × ℝ → ι → VectorForm.Field 𝓘(ℝ,E × F) (E × F)}
  {Φ : F × ℝ → E × F → F} {x : F} {n : ℕ}
local notation "J" => 𝓘(ℝ,E × F)
local notation "P" => F × ℝ
local notation "D" => E × F
set_option backward.isDefEq.respectTransparency false

open VectorForm.FreeTwo
variable [Fintype ι] [LinearOrder ι]
local notation "X" => (FreeTwo.Axis ι → ℝ)

omit [FiniteDimensional ℝ F] in
theorem third_zero {f : ℝ → F} (c : ContDiff ℝ ∞ f) (z : f 0 = 0)
    (d : HasDerivAt f 0 0) (k : ℕ) (l : k < 3) :
    iteratedDeriv k (fun a : ℝ => a • f a) 0 = 0 := by
  have g : deriv (fun a : ℝ => a • f a) = fun a => f a + a • deriv f a := by
    funext a
    simpa [add_comm] using! ((hasDerivAt_id' a).smul (c.differentiable (by simp) a).hasDerivAt).deriv
  interval_cases k
  · simp
  · simp [iteratedDeriv_succ,g,z]
  simp only [iteratedDeriv_succ,iteratedDeriv_zero,g]
  have h := (show ContDiff ℝ 1 (deriv f) from (c.of_le (by simp : (1:WithTop ℕ∞) + 1 ≤ ∞)).deriv').differentiable one_ne_zero 0
  simpa [d.deriv] using! (d.add ((hasDerivAt_id' (0:ℝ)).smul h.hasDerivAt)).deriv

theorem quad_jets (V : ι → VectorForm.Field 𝓘(ℝ,F) F) (i : ι) (q : F × X) (k : ℕ)
    (l : k < 3) : iteratedDeriv k (errorTerm fields V (quad V) i q) 0 = 0 := by
  rw [funext (quad_error V i q)]
  let v := FreeTwo.first (value V q.1) q.2
  let w := FreeTwo.second (fun i j => fderiv ℝ (coordinateWord V (.leaf j)) q.1
    (value V q.1 i)) q.2
  let u := coordinateWord V (.leaf i)
  have c : ContDiff ℝ ∞ u := contMDiff_vectorSpace_iff_contDiff.mp (V i).property
  let f (a : ℝ) := q.1 + a • v + a^2 • w
  have e : f 0 = q.1 := by simp [f]
  have d : HasDerivAt f v 0 := by
    have j := hasDerivAt_id' (0:ℝ)
    simpa [f] using! (((j.smul_const v).const_add q.1).add ((j.pow 2).smul_const w))
  apply third_zero (f:=fun a => u (f a) - u q.1 - a • fderiv ℝ u q.1 v) _ _ _ k l
  · have a : ContDiff ℝ ∞ f := by unfold f; fun_prop
    exact ((c.comp a).sub contDiff_const).sub (contDiff_id.smul contDiff_const)
  · simp [e]
  have b := (((c.differentiable (by simp) (f 0)).hasFDerivAt.comp_hasDerivAt 0 d).sub_const
    (u q.1)).sub ((hasDerivAt_id' (0:ℝ)).smul_const (fderiv ℝ u q.1 v))
  simpa [e,Function.comp_def] using! b

theorem step_three {β : Type*} [Fintype β] {A : ι → F → ℝ} (w : β → Word ι)
    (l : ∀ i, (w i).length ≤ 3)
    (r : Submodule.span ℝ (range (fun i => coordinateWord V (w i) x)) = ⊤)
    (f : ∀ i, ContDiff ℝ ∞ (A i)) :
    InteriorAt V A x :=
  finite_jets (quad_smooth V) w l r FreeTwo.rank (fun _ => project_zero _ _) f (quad_jets V)

end
end LiYau.Varying
