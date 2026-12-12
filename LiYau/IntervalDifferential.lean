import LiYau.IntervalMaximum

/-! # Evolution of the local Li–Yau expression -/

open Set Filter Topology Metric

namespace LiYau.Interval

variable {x : X} {f g : X → ℝ} {a b : ℝ}

lemma Dx.mul (hf : Dx f a x) (hg : Dx g b x) :
    Dx (fun y => f y * g y) (a * g x + f x * b) x := by
  have H := HasDerivWithinAt.mul hf hg
  rw [extI_val,extI_val] at H
  exact H

lemma Dx.sub (hf : Dx f a x) (hg : Dx g b x) :
    Dx (fun y => f y - g y) (a-b) x := HasDerivWithinAt.sub hf hg

lemma Dx.const_mul (c : ℝ) (hf : Dx f a x) :
    Dx (fun y => c * f y) (c*a) x := HasDerivWithinAt.const_mul c hf

lemma Dx.sq (hf : Dx f a x) : Dx (fun y => f y ^ 2) (2 * f x * a) x := by
  simpa only [_root_.sq,show 2 * f x * a = a * f x + f x * a by ring] using hf.mul hf

lemma Dx.div (hf : Dx f a x) (hg : Dx g b x) (h : g x ≠ 0) :
    Dx (fun y => f y / g y) (a / g x - f x / g x * (b / g x)) x := by
  have H := HasDerivWithinAt.div hf hg (by rwa [extI_val])
  rw [extI_val,extI_val] at H
  rw [show a / g x - f x / g x * (b / g x) = (a * g x - f x * b) / g x ^ 2 by field_simp]
  exact H

lemma time_div {f g : ℝ → ℝ} {t : ℝ} (hf : HasDerivAt f a t)
    (hg : HasDerivAt g b t) (h : g t ≠ 0) :
    HasDerivAt (fun s => f s / g s) (a / g t - f t / g t * (b / g t)) t := by
  convert hf.div hg h using 1
  field_simp

noncomputable section

def quantity (a b : ℝ) := a^2 - 2*b

def spaceRate (a b c : ℝ) := 2*a*(b-a*a) - 2*(c-b*a)

def timeRate (a b c d : ℝ) := 2*a*(c-a*b) - 2*(d-b*b)

def curvature (a b c d : ℝ) :=
  timeRate a b c d - 2*a*spaceRate a b c + (quantity a b + a^2)^2/2

variable {u v w p q : ℝ → X → ℝ} {I : Set ℝ} {V : Set X} {t : ℝ}

lemma HeatJet.quantity_dt (h : HeatJet I V u v w p q) (ht : t ∈ I) (hx : x ∈ V)
    (hu : u t x ≠ 0) :
    HasDerivAt (fun s => quantity (p s x / u s x) (v s x / u s x))
      (timeRate (p t x / u t x) (v t x / u t x) (q t x / u t x) (w t x / u t x)) t := by
  have ha := time_div (h.mixed t ht x) (h.base.dt t ht x hx) hu
  have hb := time_div (h.next.dt t ht x hx) (h.base.dt t ht x hx) hu
  simpa [quantity,timeRate] using (ha.pow 2).fun_sub (hb.const_mul 2)

lemma HeatJet.quantity_dx (h : HeatJet I V u v w p q) (ht : t ∈ I) (hx : x ∈ V)
    (hu : u t x ≠ 0) :
    Dx (fun y => quantity (p t y / u t y) (v t y / u t y))
      (spaceRate (p t x / u t x) (v t x / u t x) (q t x / u t x)) x :=
  ((h.base.dxx t ht x hx).div (h.base.dx t ht x hx) hu).sq.sub
    (((h.next.dx t ht x hx).div (h.base.dx t ht x hx) hu).const_mul 2)

lemma rate_dx {f g k : X → ℝ} {c d : ℝ}
    (hf : Dx f (b-a*a) x) (hg : Dx g (c-b*a) x) (hk : Dx k (d-c*a) x)
    (ef : f x = a) (eg : g x = b) :
    Dx (fun y => spaceRate (f y) (g y) (k y)) (curvature a b c d) x := by
  have H := ((hf.const_mul 2).mul (hg.sub (hf.mul hf))).sub
    ((hk.sub (hg.mul hf)).const_mul 2)
  rw [ef,eg] at H
  unfold spaceRate
  convert H using 1
  unfold curvature timeRate spaceRate quantity
  ring

lemma HeatJet.quantity_dxx (h : HeatJet I V u v w p q) (ht : t ∈ I) (hx : x ∈ V)
    (hu : u t x ≠ 0) :
    Dx (fun y => spaceRate (p t y / u t y) (v t y / u t y) (q t y / u t y))
      (curvature (p t x / u t x) (v t x / u t x) (q t x / u t x) (w t x / u t x)) x :=
  rate_dx ((h.base.dxx t ht x hx).div (h.base.dx t ht x hx) hu)
    ((h.next.dx t ht x hx).div (h.base.dx t ht x hx) hu)
    ((h.next.dxx t ht x hx).div (h.base.dx t ht x hx) hu) rfl rfl

end

end LiYau.Interval
