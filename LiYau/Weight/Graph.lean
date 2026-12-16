import LiYau.Weight.Measure

/-! # Equivalent complete graph norm for the time-changed domain -/
open Set Filter Topology MeasureTheory
open scoped ENNReal
namespace LiYau
noncomputable section
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
namespace Weight
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [MetricSpace X] {D : FormData μ F} (w : Weight μ) (H : D.IsDirichlet)


@[instance_reducible] def graphCore : InnerProductSpace.Core ℝ F where
  inner x y := inner ℝ (w.forward (D.j x)) (w.forward (D.j y)) + D.energy x y
  conj_inner_symm x y := by simp [real_inner_comm (w.forward (D.j y)), H.symm y x]
  re_inner_nonneg x := by
    simpa [real_inner_self_eq_norm_sq] using
      add_nonneg (sq_nonneg ‖w.forward (D.j x)‖) (H.nonneg x)
  add_left x y z := by simp [inner_add_left]; ring
  smul_left x y r := by simp [real_inner_smul_left,mul_add]
  definite x e := by
    rw [real_inner_self_eq_norm_sq] at e
    have z : w.transport (D.j x) = 0 := norm_eq_zero.mp (by
      change ‖w.forward (D.j x)‖ = 0
      nlinarith [H.nonneg x])
    exact H.injective (w.transport.injective (by simpa using z))

def Domain (_w : Weight μ) (_H : D.IsDirichlet) := F

instance : NormedAddCommGroup (w.Domain H) :=
  @InnerProductSpace.Core.toNormedAddCommGroup ℝ F _ _ _ (w.graphCore H)

instance : NormedSpace ℝ (w.Domain H) :=
  @InnerProductSpace.Core.toNormedSpace ℝ F _ _ _ (w.graphCore H).toCore

def linear : w.Domain H ≃ₗ[ℝ] F := LinearEquiv.refl ℝ F

theorem graph (x : w.Domain H) :
    ‖x‖^2 = ‖w.forward (D.j (w.linear H x))‖^2 + D.energy (w.linear H x) (w.linear H x) := by
  let y := w.linear H x
  change (Real.sqrt (inner ℝ (w.forward (D.j y)) (w.forward (D.j y)) + D.energy y y))^2 = _
  rw [real_inner_self_eq_norm_sq, Real.sq_sqrt (add_nonneg (sq_nonneg _) (H.nonneg y))]


private theorem bound {u v x y e c : ℝ} (hu : u^2 = x^2 + e) (hv : v^2 = y^2 + e)
    (hx : 0 ≤ x) (_hy : 0 ≤ y) (hc : 0 ≤ c) (he : 0 ≤ e) (hv' : 0 ≤ v)
    (l : x ≤ c * y) : u ≤ (c + 1) * v := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [hu,mul_pow,hv]
  have z := pow_le_pow_left₀ hx l 2
  rw [mul_pow] at z
  nlinarith [mul_nonneg (show 0 ≤ (c+1)^2 - c^2 by nlinarith) (sq_nonneg y),
    mul_nonneg (show 0 ≤ (c+1)^2 - 1 by nlinarith) he]

def equiv : w.Domain H ≃L[ℝ] F :=
  (w.linear H).toContinuousLinearEquivOfBounds (‖w.transport.symm.toContinuousLinearMap‖ + 1)
    (‖w.forward‖ + 1)
    (fun x => bound (H.graph _) (w.graph H x) (norm_nonneg _) (norm_nonneg _)
      (norm_nonneg _) (H.nonneg _) (norm_nonneg _) (by
        have l := w.transport.symm.toContinuousLinearMap.le_opNorm
          (w.transport (D.j (w.linear H x)))
        simp only [ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.symm_apply_apply] at l; exact l))
    (fun y => bound (w.graph H ((w.linear H).symm y)) (H.graph y)
      (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (H.nonneg _) (norm_nonneg _)
      (w.forward.le_opNorm _))

instance [CompleteSpace F] : CompleteSpace (w.Domain H) := by
  let e := w.equiv H
  let u : w.Domain H ≃ᵤ F := ⟨e.toEquiv,e.toContinuousLinearMap.uniformContinuous,e.symm.toContinuousLinearMap.uniformContinuous⟩
  exact u.completeSpace_iff.mpr inferInstance

end Weight
end
end LiYau
