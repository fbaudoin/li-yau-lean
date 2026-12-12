import LiYau.IntervalSection
import LiYau.ChengYau

/-! # The Borel solution class and the reflecting heat kernel -/

open MeasureTheory Set Filter Topology
namespace LiYau.Interval

noncomputable def linkKernel : LinkKernel X where
  toPEKernel := peKernel
  S := borelClass
  S_μ := rfl
  S_Γ := rfl
  Poisson_meas := borel_poisson_meas
  Poisson_mono := borel_poisson_mono
  Poisson_product _ _ _ p ho _ _ h _ _ hs := generator.spatial_product h ho hs p.1
  Poisson_energy := borel_poisson_energy
  LDom_P _ _ p _ ht := generator.heat_map p ht
  approx _ _ p := generator.approx p
  heat_sol := by
    intro f m h K hK
    have i : Integrable (fun x => f x ^ 2) volume :=
      ⟨(m.pow_const 2).aestronglyMeasurable,
        (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => sq_nonneg _)).mpr h⟩
    have hf := (memLp_two_iff_integrable_sq m.aestronglyMeasurable).mpr i
    exact ⟨_,heat_solution m.abs (hf.abs.integrable (by norm_num)) hK⟩
  dg_L2 _ hm _ _ hS hs _ hD hsep _ ht := dg_L2 hm hS hs hD hsep ht
  kernel_sol x _ hK := kernel_solution x hK
  logp_Floc _ ht x := localForm_iff.mpr (log_kernel_slope ht x).1
  local_PHI _ _ _ := ⟨1,Real.exp 2162,one_pos,Real.one_le_exp (by norm_num),
    fun R _ _ _ => borel_phi (1*R)⟩

theorem harmonic_solution {U : Set X} {u : X → ℝ} (ho : IsOpen U)
    (hu : borelClass.Poisson U u (fun _ => 0)) (hc : ContinuousOn u U)
    {K : Set (ℝ × X)} (hK : ∀ q ∈ K, q.2 ∈ U) :
    borelClass.Sol K (fun _ => u) (fun _ _ => 0) := by
  refine ⟨⟨univ,U,isOpen_univ,ho,fun q hq => ⟨trivial,hK q hq⟩,?_⟩,
    fun _ => ⟨hu.2.1,measurable_const⟩⟩
  constructor
  · let w := fun (k : ℕ) (_ : ℝ) (x : X) => if k = 0 then u x else 0
    refine ⟨w,by ext; simp [w],by ext; simp [w],fun k => ⟨?_,?_⟩⟩
    · by_cases hk : k = 0
      · simp only [w,hk,↓reduceIte]
        exact hc.comp continuous_snd.continuousOn (fun _ h => h.2)
      simp only [w,hk,↓reduceIte]
      exact continuousOn_const
    intro t _ x _
    simp only [w,Nat.succ_ne_zero,↓reduceIte]
    exact hasDerivAt_const _ _
  intro V hv hs
  obtain ⟨a,d,ha,hd,flux⟩ := hu.1 V hv hs
  refine ⟨fun _ => a,contDiffOn_const,fun _ _ => ha,?_⟩
  intro t _ v h
  have e := flux.parts hv v h
  have z : (∫ x, form.j d x * form.j v x) = 0 := by
    obtain ⟨S,_,hS,hz⟩ := h
    have z' : ∀ᵐ x ∂volume, x ∈ V → form.j d x = 0 :=
      (ae_restrict_iff' hv.measurableSet).mp hd
    apply integral_eq_zero_of_ae
    filter_upwards [z',hz] with x i j
    by_cases hx : x ∈ S
    · simp [i (hS hx)]
    simp [j hx]
  rw [z] at e
  rw [deriv_const,map_zero]
  exact e

noncomputable def cyKernel : CYKernel X where
  toLinkKernel := linkKernel
  harmonic_sol _ _ ho hu hc _ hK := harmonic_solution ho hu hc hK

end LiYau.Interval
