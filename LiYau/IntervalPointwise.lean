import LiYau.IntervalRepresentative
import LiYau.IntervalForever

/-! # Sharp pointwise Li–Yau for integrated positive Neumann solutions -/

open MeasureTheory Set Filter Topology Real

namespace LiYau.Interval

variable {I : Set ℝ} {u v w : ℝ → X → ℝ} {T : ℝ}

/-- The representative is regular in the form norm and classical even at
the reflecting endpoints. The inequality has no exceptional points. -/
def SharpVersion (I : Set ℝ) (u v : ℝ → X → ℝ) : Prop :=
  (∀ᵐ q ∂((volume : Measure ℝ).prod volume).restrict (I ×ˢ (univ : Set X)),
    u q.1 q.2 = v q.1 q.2) ∧
  form.RegularOn I univ v (timeSlice 1 v) ∧
  ClassicalOn (I ×ˢ univ) v (timeSlice 1 v) ∧
  ∀ t ∈ I, ∀ x, 0 < v t x ∧
    (spatialDeriv (v t) x / v t x)^2 - timeSlice 1 v t x / v t x ≤ 1 / (2*t)

theorem sharp_version (hi : IsOpen I) (hw : form.Weak I univ u)
    (he : ∀ᵐ q ∂((volume : Measure ℝ).prod volume).restrict (I ×ˢ (univ : Set X)),
      u q.1 q.2 = v q.1 q.2)
    (hc : ContinuousOn (fun q : ℝ × X => v q.1 q.2) (I ×ˢ univ))
    (hd : ContinuousOn (fun q : ℝ × X => w q.1 q.2) (I ×ˢ univ))
    (hp : ∀ t ∈ I, ∀ x, 0 < v t x ∧ HasDerivAt (fun r => v r x) (w t x) t)
    (hly : ∀ t ∈ I, localForm univ (fun x => log (v t x)) ∧
      ∀ᵐ y ∂volume, gamma (fun x => log (v t x)) y ≤
        deriv (fun s => log (v s y)) t + 1 / (2*t)) : SharpVersion I u v := by
  have hv := weak_congr_continuous hi isOpen_univ hw hc he
  have E (t) (ht : t ∈ I) (x : X) : timeSlice 1 v t x = w t x := by
    simpa [timeSlice] using (hp t ht x).2.deriv
  have hcl := weak_classical (v := timeSlice 1 v) hi isOpen_univ hv hc (fun q hq =>
    (E _ hq.1 _).symm ▸ (hp q.1 hq.1 q.2).2)
  refine ⟨he,weak_regular hi isOpen_univ hv hc,hcl,?_⟩
  intro t ht
  let f := fun x => (spatialDeriv (v t) x / v t x)^2 - w t x / v t x
  have H : MapsTo (fun x : X => (t,x)) univ (I ×ˢ univ) := fun _ hx => ⟨ht,hx⟩
  have c := hc.comp (by fun_prop) H
  have n := fun x (_ : x ∈ (univ : Set X)) => (hp t ht x).1.ne'
  have cf : ContinuousOn f univ :=
    (((hcl.cont.comp (by fun_prop) H).div c n).pow 2).sub ((hd.comp (by fun_prop) H).div c n)
  have ae : (fun x => min (f x) (1/(2*t))) =ᵐ[volume.restrict univ] f := by
    filter_upwards [hcl.log_energy isOpen_univ hc (fun q hq => (hp _ hq.1 _).1) ht,
      ae_restrict_of_ae (hly t ht).2] with x e l
    rw [e,((hp t ht x).2.log (hp t ht x).1.ne').deriv] at l
    exact min_eq_left (sub_le_iff_le_add'.mpr l)
  have eq := Measure.eqOn_of_ae_eq ae (cf.inf continuousOn_const) cf (by simp)
  intro x
  rw [E t ht x]
  exact ⟨(hp t ht x).1,min_eq_left_iff.mp (eq (mem_univ x))⟩

theorem weak_pointwise (hw : form.PositiveWeak T u) (hT : 0 < T) :
    ∃ v, SharpVersion (Ioo 0 T) u v := by
  obtain ⟨v,w,he,hc,hd,hp,hly⟩ := weak_li_yau hw hT
  exact ⟨v,sharp_version isOpen_Ioo hw.1 he hc hd hp hly⟩

theorem weak_pointwise_forever (hw : form.Weak (Ioi 0) univ u)
    (hp : FormData.Positive volume (Ioi 0 ×ˢ univ) u) :
    ∃ v, SharpVersion (Ioi 0) u v := by
  obtain ⟨v,w,he,hc,hd,hp,hly⟩ := weak_li_yau_forever hw hp
  exact ⟨v,sharp_version isOpen_Ioi hw he hc hd hp hly⟩

end LiYau.Interval
