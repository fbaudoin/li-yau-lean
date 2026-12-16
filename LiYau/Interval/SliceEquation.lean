import LiYau.Form.ClassSlice
import LiYau.Interval.LocalPoisson
import LiYau.Interval.Match
import LiYau.Form.Caloric

/-! # The spatial equation at every time of a smooth local form lift -/

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace LiYau.Interval

variable {I : Set ℝ} {U V : Set X} {g : ℝ → F} {v : ℝ → X → ℝ}


theorem slice_equation (hi : IsOpen I) (hw : form.Weak I U v)
    (hv : IsOpen V) (hs : closure V ⊆ U) (hc : ContDiffOn ℝ ∞ g I)
    (hg : ∀ t ∈ I, Matches V (g t) (v t)) (t : ℝ) (ht : t ∈ I) :
    LocalPoisson V (g t) (form.j (deriv g t)) := by
  intro φ hφ
  rw [← form.mass_eq]
  exact hw.slice_identity dirichlet.locality hi hv isClosed_closure.isCompact hs hc hg t ht φ hφ

end LiYau.Interval
