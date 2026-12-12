import LiYau.IntervalJetGenerator
import LiYau.IntervalWeakRegular

/-! # Positive-time heat and kernel sections as regular Borel solutions -/

open MeasureTheory Set Filter Topology
namespace LiYau.Interval

lemma continuous_lift {I : Set ℝ} {w : ℝ → X → ℝ} {a : ℝ → H}
    (c : ContinuousOn (fun q : ℝ × X => w q.1 q.2) (I ×ˢ univ))
    (e : ∀ t ∈ I, ⇑(a t) =ᵐ[volume] w t) : ContinuousOn a I := by
  obtain ⟨f,cf,ef⟩ := continuous_cut (χ := fun _ => 1) isOpen_univ continuous_const
    (subset_univ _) c
  apply (embed.continuous.comp_continuousOn cf).congr
  intro t ht
  apply Lp.ext
  filter_upwards [e t ht,ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) volume (f t)] with x i j
  rw [i,Function.comp_apply,j,ef t ht,one_mul]

/-- Joint continuity, time derivatives and the weak generator equation
at all orders give a smooth form lift, including at the physical endpoints. -/
theorem regular_of_tower {I : Set ℝ} (hi : IsOpen I) (w : ℕ → ℝ → X → ℝ)
    (c : ∀ k, ContinuousOn (fun q : ℝ × X => w k q.1 q.2) (I ×ˢ univ))
    (d : ∀ k t, t ∈ I → ∀ x, HasDerivAt (fun s => w k s x) (w (k+1) t x) t)
    (p : ∀ k t, t ∈ I → generator (w k t) (w (k+1) t)) :
    Regular I univ (w 0) (w 1) := by
  refine ⟨⟨w,rfl,rfl,fun k => ⟨c k,fun t ht x _ => d k t ht x⟩⟩,?_⟩
  choose! a b ha hb hp using p
  have ca (k) : ContinuousOn (a k) I := by
    have e := continuous_lift (a := fun t => form.j (a k t)) (c k) (ha k)
    have j := continuous_lift (c (k+1)) (hb k)
    rw [continuousOn_iff_continuous_domRestrict]
    exact poisson_continuous (a := I.domRestrict (a k)) (b := I.domRestrict (b k))
      (fun t => hp k t t.property) e.domRestrict j.domRestrict
  have ea (k t) (ht : t ∈ I) :
      ⇑(form.j (a k t)) =ᵐ[volume] fun x => 1 * w k t x := by simpa using ha k t ht
  have da (k) := lift_derivative hi isOpen_univ (χ := fun _ => 1) continuous_const
    (subset_univ _) (c k) (c (k+1)) (fun t ht x _ => d k t ht x) (ea k) (ea (k+1)) (ca (k+1))
  intro V _ _
  refine ⟨a 0,smooth_tower hi da,fun t ht => ae_restrict_of_ae (ha 0 t ht),?_⟩
  intro t ht v _
  have e : form.j (a 1 t) = b 0 t := Lp.ext ((ha 1 t ht).trans (hb 0 t ht).symm)
  rw [(da 0 t ht).deriv,form.mass_eq,e]
  exact hp 0 t ht v

variable {K : Set (ℝ × X)}

lemma row_measurable (k : ℕ) (t : ℝ) (x : X) : Measurable (timeSeries k t x) :=
  (timeSeries_joint_meas k t).comp (f := fun y : X => (x,y)) (by fun_prop)

lemma row_joint (k : ℕ) (x : X) :
    ContinuousOn (fun q : ℝ × X => timeSeries k q.1 x q.2) (Ioi 0 ×ˢ univ) :=
  (timeSeries_continuous k).comp (f := fun q : ℝ × X => (q.1,x,q.2))
    (by fun_prop) (fun _ i => ⟨i.1,trivial⟩)

lemma row_regular (x : X) :
    Regular (Ioi 0) univ (fun t => timeSeries 0 t x) (fun t => timeSeries 1 t x) :=
  regular_of_tower isOpen_Ioi (fun k t => timeSeries k t x)
    (fun k => row_joint k x) (fun k _ ht y => timeSeries_deriv k ht x y)
    (fun k _ ht => timeSeries_generator k ht x)

theorem kernel_solution (x : X) (hK : ∀ q ∈ K, 0 < q.1) :
    borelClass.Sol K (fun t => kernel t x) (fun t => timeSeries 1 t x) := by
  have h : borelClass.Sol K (fun t => timeSeries 0 t x) (fun t => timeSeries 1 t x) :=
    ⟨⟨Ioi (0:ℝ),univ,isOpen_Ioi,isOpen_univ,fun q hq => ⟨hK q hq,trivial⟩,row_regular x⟩,
      fun t => ⟨row_measurable 0 t x,row_measurable 1 t x⟩⟩
  rw [timeSeries_zero] at h
  exact h

theorem heat_solution {f : X → ℝ} (hm : Measurable f) (hf : Integrable f volume)
    (hK : ∀ q ∈ K, 0 < q.1) : borelClass.Sol K (fun t => heat t f) (heatJet 1 f) := by
  have h := regular_of_tower (I := Ioi 0) isOpen_Ioi (fun k => heatJet k f)
    (fun k => heatJet_cont k hf) (fun k _ ht x => timeSeries_integral_deriv k ht x hf)
    (fun k _ ht => heatJet_generator k ht hf)
  have z : heatJet 0 f = fun t => heat t f := by
    funext t x
    simp only [heatJet,timeSeries_zero,heat]
  rw [← z]
  exact ⟨⟨Ioi (0:ℝ),univ,isOpen_Ioi,isOpen_univ,fun q hq => ⟨hK q hq,trivial⟩,h⟩,
    fun t => ⟨heatJet_meas 0 t hm,heatJet_meas 1 t hm⟩⟩

end LiYau.Interval
