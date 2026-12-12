import LiYau.IntervalPartCoercive

/-! # The compactly supported form core of the interval part form -/

open Real MeasureTheory Set Filter Topology
namespace LiYau.Interval

variable {U : Set X} {a : F}

lemma ZeroTrace.smul (z : ZeroTrace U a) (r : ℝ) : ZeroTrace U (r • a) := by
  obtain ⟨f,c,e,h⟩ := z
  refine ⟨r • f,continuous_const.smul c,?_,fun x hx => by simp [h x hx]⟩
  rw [map_smul]
  exact (Lp.coeFn_smul _ _).trans (e.mono fun _ i => congrArg (r • ·) i)

def traceSpace (U : Set X) : Submodule ℝ F where
  carrier := {a | ZeroTrace U a}
  zero_mem' := ⟨0,continuous_zero,by rw [map_zero]; exact Lp.coeFn_zero _ _ _,fun _ _ => rfl⟩
  add_mem' := fun p q => ZeroTrace.add p q
  smul_mem' := fun r _ p => ZeroTrace.smul p r

theorem traceSpace_closed (ho : IsOpen U) : IsClosed (traceSpace U : Set F) := by
  apply isClosed_of_closure_subset
  intro a ha
  have l : (part_subHeat ho).BoundedLoss (form.j a) (form.energy a a) := by
    intro t ht
    have d : IsClosed {v : F | (part_subHeat ho).loss t (form.j v) ≤ t * form.energy v v} :=
      isClosed_le (((part_subHeat ho).loss_continuous t).comp form.j.continuous)
        (continuous_const.mul (form.energy.continuous.clm_apply continuous_id))
    exact closure_minimal (fun v z => ZeroTrace.bounded z ho t ht) d ha
  obtain ⟨b,e,z,_⟩ := (part_loss_iff ho).mp l
  exact (injective e) ▸ z

theorem ZeroTrace.core (ho : IsOpen U) (z : ZeroTrace U a) :
    a ∈ closure {v : F | form.Test U v} := by
  let r := fun n : ℕ => (1:ℝ) / 2^n
  choose v g c s e d l using fun n => z.approx (show 0 < r n by unfold r; positivity)
  have p : Tendsto (fun n => form.j (v n)) atTop (𝓝 (form.j a)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) l
      (tendsto_nhdsWithin_iff.mp (dyadic_limit zero_lt_one)).1
  have k (n : ℕ) : form.Test U (v n) := by
    refine ⟨tsupport (g n),(isClosed_tsupport _).isCompact,s n,?_⟩
    filter_upwards [e n] with x h hx
    rw [h]
    exact image_eq_zero_of_notMem_tsupport hx
  rw [Metric.mem_closure_iff]
  intro ε he
  by_contra! h
  have B : (part_subHeat ho).BoundedLoss (form.j (a+a)) (4*form.energy a a - ε^2) := by
    intro t ht
    have m := (((part_subHeat ho).loss_continuous t).tendsto _).comp
      (p.add (tendsto_const_nhds (x := form.j a)))
    have n := (((p.sub (tendsto_const_nhds (x := form.j a))).norm.pow 2).const_add
      (4 * form.energy a a - ε^2)).const_mul t
    rw [sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0),add_zero] at n
    rw [map_add]
    apply le_of_tendsto_of_tendsto m n
    apply Eventually.of_forall
    intro i
    have b := ((test_zeroTrace (k i)).add z).bounded ho t ht
    rw [map_add] at b
    apply b.trans
    apply mul_le_mul_of_nonneg_left _ ht.le
    have x := h (v i) (k i)
    rw [dist_comm,dist_eq_norm] at x
    have y := pow_le_pow_left₀ he.le x 2
    rw [graph_norm,map_sub,energy_self,map_sub,norm_sub_sq_real (grad (v i))] at y
    have w := d i
    rw [energy_self,energy_self] at w
    rw [energy_self,map_add,norm_add_sq_real,energy_self]
    linarith
  obtain ⟨b,i,_,j⟩ := (part_loss_iff ho).mp B
  rw [injective i,energy_eq,map_add,inner_add_left,inner_add_right,energy_eq] at j
  nlinarith

theorem part_core_iff (ho : IsOpen U) :
    ZeroTrace U a ↔ a ∈ closure {v : F | form.Test U v} :=
  ⟨ZeroTrace.core ho,fun h => closure_minimal (fun _ k => test_zeroTrace k)
    (traceSpace_closed ho) h⟩

end LiYau.Interval
