import LiYau.IntervalLossComparison
import LiYau.IntervalPartTrace

/-! # Finite quadratic differences force zero trace -/

open Real MeasureTheory Set Filter Topology
namespace LiYau.Interval

variable {U : Set X} {t C : ℝ} {y : X}

lemma continuous_le_ae {f g : X → ℝ} (cf : Continuous f) (cg : Continuous g)
    (e : ∀ᵐ x ∂volume, f x ≤ g x) (x : X) : f x ≤ g x := by
  have a : (fun y => min (f y) (g y)) =ᵐ[volume.restrict univ] f := by
    rw [Measure.restrict_univ]
    exact e.mono fun _ h => min_eq_left h
  have b := Measure.eqOn_of_ae_eq a (cf.min cg).continuousOn cf.continuousOn (by simp)
  exact min_eq_left_iff.mp (b (mem_univ x))

theorem part_op_trace (ho : IsOpen U) (ht : 0 < t) (u : H)
    {f : X → ℝ} (cf : Continuous f) (e : ⇑((part_subHeat ho).op t u) =ᵐ[volume] f)
    (hy : y ∉ U) : f y = 0 := by
  let B := (∑' i, timeBound 0 t i) / t
  let g := fun z => √(dist y z * B)
  have c : Continuous g := by unfold g; fun_prop
  have a : ∀ᵐ x ∂volume, ∀ᵐ z ∂volume, partKernel U t x z ≤ g z := by
    apply ae_of_all
    intro x
    filter_upwards [part_boundary_estimate ht x hy] with z l
    apply (le_abs_self _).trans
    rw [← sqrt_sq_eq_abs]
    exact sqrt_le_sqrt (l.trans (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right ((kernel_good ht).le x x) ht.le) dist_nonneg))
  have m : MeasurableSet {p : X × X | partKernel U t p.1 p.2 ≤ g p.2} :=
    measurableSet_le (part_good ho ht).meas (c.measurable.comp measurable_snd)
  have v : ∀ᵐ z ∂volume, |f z| ≤ g z * (∫ x, ‖u x‖) := by
    filter_upwards [(Measure.ae_ae_comm m).mp a,e.symm.trans ((part_subHeat ho).op_ae ht u)]
      with z l ez
    rw [ez,← integral_const_mul,← Real.norm_eq_abs]
    apply norm_integral_le_of_norm_le ((intH u).norm.const_mul (g z))
    filter_upwards [l] with x hx
    rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (part_nonneg _ _ _ _),part_symm U t z x]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
  have d := continuous_le_ae cf.abs (c.mul continuous_const) v y
  simpa [g] using d

theorem trace_closed_of_energy_bound {w : ℕ → F} {a : F}
    (ht : Tendsto (fun n => form.j (w n)) atTop (𝓝 (form.j a)))
    (hb : ∀ n, form.energy (w n) (w n) ≤ C) (hz : ∀ n, ZeroTrace U (w n)) : ZeroTrace U a := by
  obtain ⟨f,c,e,_⟩ := form_oscillation a
  refine ⟨f,c,e,fun y hy => ?_⟩
  have h (n : ℕ) : ∀ᵐ z ∂volume, form.j (w n) z ^ 2 ≤ dist y z * C := by
    obtain ⟨p,cp,ep,d⟩ := form_oscillation (w n)
    obtain ⟨g,cg,eg,b⟩ := hz n
    have eq : EqOn p g univ := Measure.eqOn_of_ae_eq (by simpa using ep.symm.trans eg)
      cp.continuousOn cg.continuousOn (by simp)
    filter_upwards [ep] with z ez
    have l := d y z
    rw [eq (mem_univ y),b y hy,sub_zero] at l
    rw [ez]
    exact l.trans (mul_le_mul_of_nonneg_left (hb n) dist_nonneg)
  obtain ⟨p,_,l⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae
  have v : ∀ᵐ z ∂volume, f z ^ 2 ≤ dist y z * C := by
    filter_upwards [l,e,ae_all_iff.mpr h] with z d ez b
    rw [← ez]
    exact le_of_tendsto' (d.pow 2) fun n => b (p n)
  have d := continuous_le_ae (c.pow 2) (by fun_prop) v y
  simp at d
  nlinarith

theorem form_of_part_loss (ho : IsOpen U) {u : H}
    (b : (part_subHeat ho).BoundedLoss u C) :
    ∃ a : F, form.j a = u ∧ ZeroTrace U a ∧ form.energy a a ≤ 2*C := by
  obtain ⟨a,e,d⟩ := b.form
  refine ⟨a,e,?_,d⟩
  have p (n : ℕ) : (0:ℝ) < 1 / 2^n := by positivity
  choose w hw hB using fun n => b.regularized (p n)
  have l : Tendsto (fun n => form.j (w n)) atTop (𝓝 (form.j a)) := by
    simp_rw [hw,e]
    exact b.strong.comp (dyadic_limit zero_lt_one)
  apply trace_closed_of_energy_bound l hB
  intro n
  obtain ⟨f,cf,hf,_⟩ := form_oscillation (w n)
  refine ⟨f,cf,hf,fun y hy => ?_⟩
  rw [hw] at hf
  exact part_op_trace ho (p n) u cf hf hy

end LiYau.Interval
