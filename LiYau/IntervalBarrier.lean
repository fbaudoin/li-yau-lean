import LiYau.IntervalDifferential

/-! # The spatial barrier in the local differential Harnack estimate -/

open Set Filter Topology Metric

namespace LiYau.Interval

noncomputable section

def cap (c R : ℝ) (x : X) := R^2 - ((x:ℝ)-c)^2

def capRate (h d F G : ℝ) := h^2 * G - 4*h*d*F

def capSecond (h d F G H : ℝ) := h^2 * H - 8*h*d*G + (8*d^2 - 4*h)*F

lemma Dx.coord (c : ℝ) (x : X) : Dx (fun y => (y:ℝ) - c) 1 x := by
  apply HasDerivWithinAt.congr_of_eventuallyEq
    (((hasDerivAt_id' (x:ℝ)).sub_const c).hasDerivWithinAt)
  · filter_upwards [self_mem_nhdsWithin] with y hy
    exact extI_val (fun z => (z:ℝ) - c) ⟨y,hy⟩
  · exact extI_val _ _

lemma Dx.cap (c R : ℝ) (x : X) : Dx (Interval.cap c R) (-2*((x:ℝ)-c)) x := by
  have hc : Dx (fun _ => R^2) 0 x := (hasDerivAt_const _ _).hasDerivWithinAt
  unfold Interval.cap
  simpa only [Interval.cap,mul_one,zero_sub,neg_mul] using hc.sub (Dx.coord c x).sq

variable {x : X} {f g : X → ℝ} {a b : ℝ}

lemma cap_dx (c R : ℝ) (hf : Dx f a x) :
    Dx (fun y => cap c R y ^ 2 * f y) (capRate (cap c R x) (x-c) (f x) a) x := by
  convert (Dx.cap c R x).sq.mul hf using 1
  unfold capRate
  ring

lemma cap_dxx (c R : ℝ) (hf : Dx f (g x) x) (hg : Dx g b x) :
    Dx (fun y => capRate (cap c R y) (y-c) (f y) (g y))
      (capSecond (cap c R x) (x-c) (f x) (g x) b) x := by
  have hd := Dx.cap c R x
  unfold capRate
  convert (hd.sq.mul hg).sub ((((hd.const_mul 4).mul (Dx.coord c x))).mul hf) using 1
  unfold capSecond
  ring

/-- Absorb the drift by the square in the evolution identity. -/
lemma barrier_algebra {τ h d a F G T r : ℝ}
    (ht : 0 < τ) (hh : 0 < h) (hf : 0 < F)
    (ht' : τ ≤ 4*r^2) (hh' : h ≤ 4*r^2) (hd : d^2 ≤ 4*r^2)
    (htm : 0 ≤ F + τ*T) (hm : capRate h d F G = 0)
    (hm' : capSecond h d F G (T - 2*a*G + (F+a^2)^2/2) ≤ 0) :
    τ * (h^2 * F) ≤ 1440*r^4 := by
  unfold capRate at hm
  unfold capSecond at hm'
  have hg : h*G = 4*d*F := by
    apply mul_left_cancel₀ hh.ne'
    linarith
  have H : τ * (h^2 * F) ≤ 2*(40*τ*d^2 + 4*τ*h + h^2) := by
    apply le_of_mul_le_mul_right _ hf
    have H₁ := mul_le_mul_of_nonneg_left hm' ht.le
    have H₂ := mul_nonneg (sq_nonneg h) htm
    have H₃ := mul_nonneg (mul_nonneg ht.le hf.le) (sq_nonneg (h*a - 4*d))
    have H₄ := mul_nonneg (mul_nonneg ht.le (sq_nonneg h)) (sq_nonneg (a^2))
    linarith only [H₁,H₂,H₃,H₄,congrArg (fun z => τ*d*z) hg,
      congrArg (fun z => τ*a*z) hm]
  apply H.trans
  have H₁ := mul_le_mul ht' hd (sq_nonneg d) (by positivity)
  have H₂ := mul_le_mul ht' hh' hh.le (by positivity)
  have H₃ := pow_le_pow_left₀ hh.le hh' 2
  linarith

end

end LiYau.Interval
