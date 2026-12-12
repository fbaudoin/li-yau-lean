import LiYau.PHIWeak
import LiYau.FormFoundations

/-! # Theorem D(a) for the integrated form equation -/

open MeasureTheory Set Metric Filter Topology
open LiYau.FormData

namespace LiYau.LinkKernel

variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [ProperSpace X] [SecondCountableTopology X] [GeodesicSpace X]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (G : LinkKernel X)
  {D : FormData G.μ F} {R₀ : ℝ}
  (hc : Compatible G.toEnergyStructure D) (hd : D.IsDirichlet)
  (hrg : D.AcceptsRegular G.S) (hpo : D.AcceptsPoisson G.S)


omit [ProperSpace X] [GeodesicSpace X] [CompleteSpace F] in
/-- For the converse only, identify regular solutions on closed cylinders
as solutions of the integrated equation on a neighborhood. -/
theorem PHI_of_form_PHI {r₀ C : ℝ} (h : D.WeakPHI r₀ C)
    (hsol : ∀ s z r v vt, 0 < r → G.S.Sol (cyl s z r) v vt →
      ∃ I U, IsOpen I ∧ IsOpen U ∧ cyl s z r ⊆ I ×ˢ U ∧ D.Weak I U v) :
    G.S.PHI r₀ C := by
  have : IsLocallyFiniteMeasure G.μ :=
    ⟨fun z => ⟨ball z 1,ball_mem_nhds z one_pos,G.measure_ball_lt_top z 1⟩⟩
  have := G.isOpenPosMeasure
  intro s z r hr hrr v vt hv hv0 q hq q' hq'
  have hcyl : cyl s z (2 * r) = Icc (s - 4 * r ^ 2) s ×ˢ closedBall z (2 * r) := by
    rw [cyl, mul_pow]; norm_num
  obtain ⟨hvc, -, -⟩ := G.S.sol_cont hv
  have hAK : Icc (s - 3 * r ^ 2) (s - 2 * r ^ 2) ×ˢ ball z r ⊆
      Icc (s - 4 * r ^ 2) s ×ˢ closedBall z (2 * r) := by
    intro p hp
    obtain ⟨⟨h1, h2⟩, h3⟩ := hp
    exact Set.mem_prod.2 ⟨Set.mem_Icc.2 ⟨by nlinarith, by nlinarith⟩,
      ball_subset_closedBall (ball_subset_ball (by linarith) h3)⟩
  have hBK : Icc (s - r ^ 2) s ×ˢ ball z r ⊆ Icc (s - 4 * r ^ 2) s ×ˢ closedBall z (2 * r) := by
    intro p hp
    obtain ⟨⟨h1, h2⟩, h3⟩ := hp
    exact Set.mem_prod.2 ⟨Set.mem_Icc.2 ⟨by nlinarith, h2⟩,
      ball_subset_closedBall (ball_subset_ball (by linarith) h3)⟩

  obtain ⟨I,U,hi,hu,hs,hw⟩ := hsol s z (2*r) v vt (by positivity) (hcyl.symm ▸ hv)
  have hae := h s z r hr hrr hi hu hs hw (ae_of_all _ fun q hq => hv0 q (hcyl ▸ hq))
  have hU : IsOpen (Ioo (s - 3 * r ^ 2) (s - 2 * r ^ 2) ×ˢ ball z r) := isOpen_Ioo.prod isOpen_ball
  have hV : IsOpen (Ioo (s - r ^ 2) s ×ˢ ball z r) := isOpen_Ioo.prod isOpen_ball
  have hUA : Ioo (s - 3 * r ^ 2) (s - 2 * r ^ 2) ×ˢ ball z r ⊆
      Icc (s - 3 * r ^ 2) (s - 2 * r ^ 2) ×ˢ ball z r := prod_mono Ioo_subset_Icc_self Subset.rfl
  have hVB : Ioo (s - r ^ 2) s ×ˢ ball z r ⊆ Icc (s - r ^ 2) s ×ˢ ball z r :=
    prod_mono Ioo_subset_Icc_self Subset.rfl
  have hpt := le_of_ae_ae ((volume : Measure ℝ).prod G.μ) hU hV
    (hvc.mono (hUA.trans hAK)) (hvc.mono (hVB.trans hBK)) hae
  exact le_extend_closure (f := fun p : ℝ × X => v p.1 p.2)
    (g := fun p : ℝ × X => C * v p.1 p.2)
    (Icc_prod_subset_closure (by nlinarith) (ball z r))
    (Icc_prod_subset_closure (by nlinarith) (ball z r))
    (fun x hx => ((hvc x (hAK hx)).mono (hUA.trans hAK)))
    (fun y hy => ((continuousOn_const.mul hvc) y (hBK hy)).mono (hVB.trans hBK)) hpt q hq q' hq'

include hc hd hrg hpo in
theorem localChar_i_iff_a_form (hR₀ : 0 < R₀)
    (hsol : ∀ s z r v vt, 0 < r → G.S.Sol (cyl s z r) v vt →
      ∃ I U, IsOpen I ∧ IsOpen U ∧ cyl s z r ⊆ I ×ˢ U ∧ D.Weak I U v) :
    (∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧ G.LY A (A / R₀ ^ 2) δ) ↔
    (∃ r C E : ℝ, 0 < r ∧ r ≤ R₀ ∧ 1 ≤ C ∧ 1 ≤ E ∧
      D.WeakPHI r C ∧ G.S.PE r E) := by
  constructor
  · intro h
    obtain ⟨r,C,E,hr,hr',hC,hE,hp,he⟩ := (G.localChar_i_iff_a hR₀).mp h
    obtain ⟨A,δ,hA,hδ,hLY⟩ := h
    have hel := G.elliptic_of_LY hA (by positivity) hδ hLY hc hpo
    have : IsLocallyFiniteMeasure G.μ :=
      ⟨fun z => ⟨ball z 1,ball_mem_nhds z one_pos,G.measure_ball_lt_top z 1⟩⟩
    have := G.isOpenPosMeasure
    exact ⟨r,C,E,hr,hr',hC,hE,weakPHI_of_regular hc hd hel hrg hp,he⟩
  rintro ⟨r,C,E,hr,hr',hC,hE,hp,he⟩
  exact (G.localChar_i_iff_a hR₀).mpr ⟨r,C,E,hr,hr',hC,hE,G.PHI_of_form_PHI hp hsol,he⟩

end LiYau.LinkKernel
