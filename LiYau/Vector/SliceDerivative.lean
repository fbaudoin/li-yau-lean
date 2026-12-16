import LiYau.Vector.SliceSplit

/-! # Differential of a transverse flow extension -/
open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau
noncomputable section
variable {E H X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
namespace VectorForm
variable {v : Field I X} [Fintype ι] {V : ι → Field I X}
  {f g : X → ℝ} {x : X}
variable {y z : X} {r s t : ℝ} {γ : ℝ → X} {a : ι → ℝ}
variable [FiniteDimensional ℝ E] {P : Submodule ℝ E} {u w : E} {ψ : E → X}
open VectorField
local notation "J" => 𝓘(ℝ,E)
local instance : IsManifold I (minSmoothness ℝ 2) X := IsManifold.of_le (n:=∞) (by simp)
set_option backward.isDefEq.respectTransparency false
local notation "T" => 𝓘(ℝ,ℝ)
local notation "K" => ModelWithCorners.prod T I
variable {F : ℝ × X → X} {L : E →L[ℝ] ℝ} {R : E →L[ℝ] E}

omit [FiniteDimensional ℝ E] in
theorem initial_derivative (c : ContMDiffAt K I ∞ F (0,x))
    (e : ∀ y, F (0,y) = y)
    (d : HasMFDerivAt T I (fun t => F (t,x)) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight (v.val (F (0,x)))))
    (t : ℝ) (b : E) :
    (mfderiv K I F (0,x) (t,b) : E) = t • (show E from v.val x) + b := by
  rw [mfderiv_prod_eq_add_apply (c.mdifferentiableAt (by simp))]
  have m : (fun y => F (0,y)) = id := funext e
  simp only [d.mfderiv,ContinuousLinearMap.smulRight_apply]
  rw [e,m,mfderiv_id]
  rfl

private theorem inv {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
      [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ A] [FiniteDimensional ℝ B]
      (D : A →L[ℝ] B) (h : Function.Bijective D) : D.IsInvertible :=
    ⟨(LinearEquiv.ofBijective D.toLinearMap h).toContinuousLinearEquiv,rfl⟩

theorem slice_derivative_extend (b : (mfderiv J I ψ u).IsInvertible)
    (c : ContMDiffAt J I ∞ ψ u) (l : L u = 0) (q : R u = u)
    (a : ∀ z, L z • (show E from mpullback J I ψ v.val u) + R z = z)
    (k : ContMDiffAt K I ∞ F (0,ψ u)) (e : ∀ y, F (0,y) = y)
    (d : HasMFDerivAt T I (fun t => F (t,ψ u)) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight (v.val (F (0,ψ u))))) :
    (mfderiv J I (fun z => F (L z,ψ (R z))) u).IsInvertible := by
  have g : HasMFDerivAt J I ψ (R u) (mfderiv J I ψ (R u)) := by
    rw [q]
    exact (c.mdifferentiableAt (by simp)).hasMFDerivAt
  have i := L.hasFDerivAt.hasMFDerivAt.prodMk
    (g.comp u R.hasFDerivAt.hasMFDerivAt)
  have f : MDifferentiableAt K I F (L u,ψ (R u)) := by
    rw [q,l]
    exact k.mdifferentiableAt (by simp)
  have j := f.hasMFDerivAt.comp u i
  rw [show mfderiv J I (fun z => F (L z,ψ (R z))) u = _ from j.mfderiv]
  apply inv (A:=E) (B:=E)
  suffices h : (fun z : E => (mfderiv K I F (L u,ψ (R u))
      (L z,mfderiv J I ψ (R u) (R z)) : E)) = fun z : E => (mfderiv J I ψ u z : E) by
    have y := (show Function.Bijective (fun z : E => (mfderiv J I ψ u z : E)) from b.bijective)
    rw [← h] at y
    exact y
  funext z
  rw [q,l,initial_derivative k e d]
  have w : v.val (ψ u) = mfderiv J I ψ u (mpullback J I ψ v.val u) := b.inverse_apply_eq.mp rfl
  have t := congrArg (mfderiv J I ψ u) (a z)
  rw [map_add,map_smul,← w] at t
  exact t

end VectorForm
end
end LiYau
