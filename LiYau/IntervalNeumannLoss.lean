import LiYau.IntervalLossComparison

/-! # Exact recovery of the Neumann energy by semigroup differences -/

open Real MeasureTheory Set Filter Topology
namespace LiYau.Interval

theorem truncation_tendsto (a : F) : Tendsto (truncation (form.j a)) atTop (𝓝 a) := by
  have b (n : ℕ) : ‖truncation (form.j a) n‖^2 ≤ ‖a‖^2 := by
    have l := sq_nonneg ‖truncation (form.j a) n - a‖
    rw [norm_sub_sq_real,truncation_inner _ a (fun _ _ => rfl)] at l
    linarith
  obtain ⟨v,hv⟩ := cauchySeq_tendsto_of_complete (truncation_cauchy _ b)
  rwa [show v = a from injective (truncation_identify hv)] at hv

lemma truncation_loss_limit (u : H) (n : ℕ) :
    Tendsto (fun t => neumann_subHeat.loss t (form.j (truncation u n)) / t)
      (𝓝[>] 0) (𝓝 (form.energy (truncation u n) (truncation u n))) := by
  apply (truncation_limit u n).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [SubHeat.loss,neumann_op ht]

theorem neumann_loss_bound (a : F) :
    neumann_subHeat.BoundedLoss (form.j a) (form.energy a a) := by
  intro t ht
  have h := truncation_tendsto a
  have l := ((neumann_subHeat.loss_continuous t).tendsto (form.j a)).comp
    ((form.j.continuous.tendsto a).comp h)
  have k := (grad.continuous.tendsto a).comp h
  rw [energy_self]
  apply le_of_tendsto_of_tendsto' l ((k.norm.pow 2).const_mul t)
  intro n
  exact (neumann_subHeat.bounded_of_limit _ (truncation_loss_limit (form.j a) n) t ht).trans_eq
    (by rw [energy_self]; rfl)

theorem neumann_loss_limit (a : F) :
    Tendsto (fun t => neumann_subHeat.loss t (form.j a) / t) (𝓝[>] 0)
      (𝓝 (form.energy a a)) := by
  apply tendsto_order.mpr
  constructor
  · intro r hr
    have l : Tendsto (fun n => form.energy (truncation (form.j a) n) (truncation (form.j a) n))
        atTop (𝓝 (form.energy a a)) := by
      simp only [energy_self]
      exact ((grad.continuous.tendsto a).comp (truncation_tendsto a)).norm.pow 2
    obtain ⟨n,hn⟩ := (l.eventually (lt_mem_nhds hr)).exists
    filter_upwards [(truncation_loss_limit (form.j a) n).eventually (lt_mem_nhds hn),
      self_mem_nhdsWithin] with t h ht
    have hp : 0 < t := ht
    apply lt_of_lt_of_le h
    apply div_le_div_of_nonneg_right _ hp.le
    rw [SubHeat.loss,SubHeat.loss,neumann_op hp,neumann_op hp]
    exact truncation_loss _ n hp.le
  intro r hr
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hp : 0 < t := ht
  apply lt_of_le_of_lt _ hr
  rw [div_le_iff₀ hp,mul_comm]
  exact neumann_loss_bound a t hp

end LiYau.Interval
