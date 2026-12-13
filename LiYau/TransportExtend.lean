import LiYau.TransportMotion

/-! # Extending a controlled family by a short flow -/
open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau.VectorForm.Transport
noncomputable section
variable {E P ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P] {x : E} {s : P} {F : P × E → E}
  {U W : Set E}
local notation "J" => 𝓘(ℝ,E)
variable [MeasurableSpace E] [BorelSpace E] (ν : Measure E) [ν.IsAddHaarMeasure]
variable [Fintype ι] {V : ι → Field 𝓘(ℝ,E) E} {u : E}
  {M : E × E → E} {G : ℝ × E → E}
local notation "τ" => (volume : Measure ℝ)

variable {ν}

theorem Motion.extend (m : Motion ν V U x u M) (k : IsCompact U) (i : ι)
    (g : ∀ y, G (0,y) = y)
    (j : ∀ᶠ z in 𝓝 ((0:ℝ),M (u,x)), ContDiffAt ℝ ∞ G z ∧ Tracks G (V i) z) :
    ∃ W ∈ 𝓝 x, IsCompact W ∧ ∃ D : ℝ, 0 ≤ D ∧
      ∀ᶠ z in 𝓝 ((0:ℝ),u), ContinuousOn (fun y => traceMap G M (z,y)) W ∧
        Moves ν V U W D (fun y => traceMap G M (z,y)) := by
  obtain ⟨c,b,o,W₀,h₀,k₀,D,p,a⟩ := m
  have r := regular_trace c j
  have l : U ∈ 𝓝 (traceMap G M ((0,u),x)) := by
    simpa [traceMap,g] using (mem_interior_iff_mem_nhds.mp o)
  obtain ⟨S,h,W₁,h₁,k₁,C,q,t₀⟩ := push ν (r.mono fun _ v => v.1)
    (by rw [part_trace c.self_of_nhds g r.self_of_nhds.1]; exact b) k l
  obtain ⟨B,hB,W₂,h₂,_,k₂,e⟩ := rectangle r
  let W := W₀ ∩ W₁ ∩ W₂
  have kw : IsCompact W := (k₀.inter k₁).inter k₂
  have H := inter_mem h hB
  rw [nhds_prod_eq] at H
  obtain ⟨T,hT,A,hA,z⟩ := mem_prod_iff.mp H
  obtain ⟨d,y,n⟩ := Metric.mem_nhds_iff.mp hT
  obtain ⟨δ,w₁,w₂⟩ := exists_between y
  let L := Icc (-δ) δ
  have v : L ⊆ T := fun s u => n (by rw [mem_ball,dist_zero_right,Real.norm_eq_abs]
                                     exact lt_of_le_of_lt (abs_le.mpr u) w₂)
  have lp : L ∈ 𝓝 (0:ℝ) := Icc_mem_nhds (neg_neg_of_pos w₁) w₁
  refine ⟨W,inter_mem (inter_mem h₀ h₁) h₂,kw,(τ).real L * C + D,by positivity,?_⟩
  rw [nhds_prod_eq]
  filter_upwards [prod_mem_prod lp (inter_mem hA a)] with Z iZ
  obtain ⟨s,r₀⟩ := Z
  obtain ⟨s₁,r₁,r₂,r₃⟩ := iZ
  have tr (t) (l : t ∈ L) := z (show (t,r₀) ∈ T ×ˢ A from ⟨v l,r₁⟩)
  have d₁ : ContinuousOn (fun z : ℝ × E => G (z.1,M (r₀,z.2))) (L ×ˢ W) := by
    intro z h
    have d := (e _ (tr z.1 h.1).2 z.2 h.2.2).1
    exact (d.continuousAt.comp (f := fun z : ℝ × E => ((z.1,r₀),z.2))
      (by fun_prop)).continuousWithinAt
  have d₂ : ContinuousOn (fun y => traceMap G M ((s,r₀),y)) W :=
    d₁.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ i => ⟨s₁,i⟩)
  have w : W ⊆ W₀ := fun _ h => h.1.1
  refine ⟨d₂,append (smaller r₃ k₀ w r₂) kw (r₂.mono w) d₂ ?_⟩
  intro f c
  rw [mul_assoc]
  apply action ν r₀ i kw g (fun t l y h => (e _ (tr t l).2 y h.2).2) d₁ (r₂.mono w) s₁ c
  intro t l
  have r := tr t l
  refine le_trans ?_ ((t₀ (t,r₀) r.1).2 _ (horizontalNorm_continuous V c.contMDiff).continuousOn
    (fun _ => Real.sqrt_nonneg _))
  have a₁ : ContinuousOn (fun y => traceMap G M ((t,r₀),y)) W₁ := by
    intro y i
    exact (((t₀ (t,r₀) r.1).1 y i).1.continuousAt.comp
      (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  exact setIntegral_mono_set
    (((horizontalNorm_continuous V c.contMDiff).comp_continuousOn a₁).integrableOn_compact k₁)
    (ae_of_all _ fun _ => Real.sqrt_nonneg _) (Eventually.of_forall (fun _ h => h.1.2))


theorem Motion.step (m : Motion ν V U x u M) (k : IsCompact U) (i : ι)
    (g : ∀ y, G (0,y) = y)
    (j : ∀ᶠ z in 𝓝 ((0:ℝ),M (u,x)), ContDiffAt ℝ ∞ G z ∧ Tracks G (V i) z)
    {R : E →L[ℝ] E} {L : E →L[ℝ] ℝ} (a : R u = u) (b : L u = 0) :
    Motion ν V U x u (fun z => G (L z.1,M (R z.1,z.2))) := by
  let D := fun z : E × E => (L z.1,M (R z.1,z.2))
  have p : Tendsto (fun z : E × E => (R z.1,z.2)) (𝓝 (u,x)) (𝓝 (u,x)) := by
    simpa [a] using ((R.continuous.comp continuous_fst).prodMk continuous_snd).continuousAt
      (x := (u,x)) |>.tendsto
  have t : Tendsto D (𝓝 (u,x)) (𝓝 ((0:ℝ),M (u,x))) := by
    have v : Tendsto (fun z : E × E => L z.1) (𝓝 (u,x)) (𝓝 0) := by
      simpa [b,Function.comp_def] using ((L.continuous.comp continuous_fst).continuousAt (x := (u,x))).tendsto
    exact v.prodMk_nhds (m.1.self_of_nhds.continuousAt.tendsto.comp p)
  have c : ∀ᶠ z in 𝓝 (u,x), ContDiffAt ℝ ∞ (G ∘ D) z := by
    filter_upwards [t.eventually j,p.eventually m.1] with z h r
    exact h.1.comp z ((L.contDiff.contDiffAt.comp z contDiffAt_fst).prodMk
      (r.comp z ((R.contDiff.contDiffAt.comp z contDiffAt_fst).prodMk contDiffAt_snd)))
  refine ⟨c,?_,by simpa [a,b,g] using m.2.2.1,?_⟩
  · have e := (part_spec m.1.self_of_nhds).fderiv
    change (part (G ∘ D) (u,x)).IsInvertible
    rw [← (part_spec c.self_of_nhds).fderiv]
    simpa [D,Function.comp_def,a,b,g,e] using m.2.1
  obtain ⟨W,h,l,C,q,r⟩ := m.extend k i g j
  have w : Tendsto (fun z => (L z,R z)) (𝓝 u) (𝓝 (0,u)) := by
    simpa [a,b] using (L.continuous.prodMk R.continuous).continuousAt (x := u) |>.tendsto
  exact ⟨W,h,l,C,q,w.eventually r⟩


omit [BorelSpace E] [ν.IsAddHaarMeasure] in
theorem Motion.near (m : Motion ν V U x u M) :
    ∀ᶠ z in 𝓝 u, Motion ν V U x z M := by
  obtain ⟨c,b,o,W,h,k,D,p,a⟩ := m
  have t : Tendsto (fun z => (z,x)) (𝓝 u) (𝓝 (u,x)) := continuousAt_id.prodMk continuousAt_const
  have d := (part_cont c.self_of_nhds).eventually (lt_mem_nhds (nonsingular.mp b))
  have g := c.self_of_nhds.continuousAt.eventually (isOpen_interior.mem_nhds o)
  filter_upwards [t.eventually (eventually_eventually_nhds.mpr c),t.eventually d,t.eventually g,
    eventually_eventually_nhds.mpr a] with z i j l f
  exact ⟨i,nonsingular.mpr j,l,W,h,k,D,p,f⟩

end
end LiYau.VectorForm.Transport
