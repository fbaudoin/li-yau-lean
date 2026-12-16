import LiYau.CD.Calculus

/-! # Time weights and the completed square in the curvature-dimension estimate -/
open Set Filter Topology Real
namespace LiYau.Curvature
noncomputable section
variable {t b N R c κ ρ : ℝ}


def timeWeight (b R t : ℝ) := b*t^2 + 2*R*t^3/3
def loss (b N R t : ℝ) := N/2 * (b^2*t + b*R*t^2 + R^2*t^3/3)

theorem weight_deriv (b R t : ℝ) :
    HasDerivAt (timeWeight b R) (2*t*(b+R*t)) t := by
  unfold timeWeight
  convert (((hasDerivAt_id' t).pow 2).const_mul b).add
    ((((hasDerivAt_id' t).pow 3).const_mul (2*R)).div_const 3) using 1
  ring

theorem loss_deriv (b N R t : ℝ) :
    HasDerivAt (loss b N R) (N/2*(b+R*t)^2) t := by
  unfold loss
  convert ((((hasDerivAt_id' t).const_mul (b^2)).add
    (((hasDerivAt_id' t).pow 2).const_mul (b*R))).add
      ((((hasDerivAt_id' t).pow 3).const_mul (R^2)).div_const 3)).const_mul (N/2) using 1
  ring

/-- At these weights the horizontal and vertical gradient terms cancel.
The remaining expression is minus a square. -/
theorem square_bound {L G Z q H V : ℝ} (n : 0 < N) (p : 0 < c) (i : 0 < t)
    (j : b = 1+κ/c) (k : 3*c = 2*ρ) (e : q = L+G)
    (l : L^2/N + (-R-κ/(c*t))*G + ρ*Z ≤ H + c*t*V) :
    2*t*G + 3*c*t^2*Z - 2*t*(b+R*t)*q - 2*t^2*(H+c*t*V) ≤
      N/2*(b+R*t)^2 := by
  have a : 2*t*G + 3*c*t^2*Z - 2*t*(b+R*t)*q -
      2*t^2*(L^2/N + (-R-κ/(c*t))*G + ρ*Z) - N/2*(b+R*t)^2 =
      -(2*t*L + N*(b+R*t))^2/(2*N) := by
    rw [j,e,show ρ = 3*c/2 by linarith]
    field_simp
    ring
  have z : -(2*t*L + N*(b+R*t))^2/(2*N) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
  exact (sub_le_sub_left (mul_le_mul_of_nonneg_left l (by positivity : 0 ≤ 2*t^2)) _).trans
    (sub_nonpos.mp (a.le.trans z))

end
end LiYau.Curvature
