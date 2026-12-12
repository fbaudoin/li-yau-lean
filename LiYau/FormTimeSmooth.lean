import LiYau.FormCaloric
import LiYau.WeakRegularity

/-! # Joint continuity of all time derivatives of a continuous weak solution -/

open MeasureTheory Set Metric Filter Topology

namespace LiYau

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [ProperSpace X]

namespace SolClass

/-- Uniform local approximation by a tower of regular solutions implies
joint continuity of the entire tower of scalar time derivatives. -/
theorem time_derivatives (S : SolClass X) {r₀ C : ℝ} (hphi : S.PHI r₀ C)
    (hC : 1 ≤ C) (hr : 0 < r₀) {O : Set (ℝ × X)} (ho : IsOpen O)
    {w : ℕ → ℕ → ℝ → X → ℝ} {u : ℝ → X → ℝ}
    (hc : ContinuousOn (fun q : ℝ × X => u q.1 q.2) O)
    (hlim : TendstoLocallyUniformlyOn (fun n (q : ℝ × X) => w n 0 q.1 q.2)
      (fun q => u q.1 q.2) atTop O)
    (hreg : ∀ s z r, 0 < r → cyl s z r ⊆ O →
      ∀ᶠ n in atTop, ∀ k, S.Sol (cyl s z r) (w n k) (w n (k+1))) :
    ∀ k : ℕ, ContinuousOn (fun q : ℝ × X => iteratedDeriv k (fun t => u t q.2) q.1) O ∧
      TendstoLocallyUniformlyOn (fun n (q : ℝ × X) => w n k q.1 q.2)
        (fun q => iteratedDeriv k (fun t => u t q.2) q.1) atTop O ∧
      ∀ q ∈ O, HasDerivAt (iteratedDeriv k (fun t => u t q.2))
        (iteratedDeriv (k+1) (fun t => u t q.2) q.1) q.1 := by
  let f := fun k t x => iteratedDeriv k (fun t => u t x) t
  have step (k : ℕ) (H : TendstoLocallyUniformlyOn (fun n (q : ℝ × X) => w n k q.1 q.2)
      (fun q => f k q.1 q.2) atTop O) :
      ContinuousOn (fun q : ℝ × X => f (k+1) q.1 q.2) O ∧
      TendstoLocallyUniformlyOn (fun n (q : ℝ × X) => w n (k+1) q.1 q.2)
        (fun q => f (k+1) q.1 q.2) atTop O ∧
      ∀ q ∈ O, HasDerivAt (fun t => f k t q.2) (f (k+1) q.1 q.2) q.1 := by
    obtain ⟨v,hv,hl,hd⟩ := S.deriv_of_approx hphi hC hr ho
      (fun n => w n k) (fun n => w n (k+1))
      (fun s z r hr hs => (hreg s z r hr hs).mono fun _ hn => hn k) H
    have e : EqOn v (fun q => f (k+1) q.1 q.2) O := by
      intro q hq
      dsimp only [f]
      rw [iteratedDeriv_succ]
      exact (hd q hq).deriv.symm
    exact ⟨hv.congr e.symm,hl.congr_right e,fun q hq => (hd q hq).congr_deriv (e hq)⟩
  have lim (k : ℕ) : ContinuousOn (fun q : ℝ × X => f k q.1 q.2) O ∧
      TendstoLocallyUniformlyOn (fun n (q : ℝ × X) => w n k q.1 q.2)
        (fun q => f k q.1 q.2) atTop O := by
    induction k with
    | zero => simpa only [f,iteratedDeriv_zero] using And.intro hc hlim
    | succ k ih => exact ⟨(step k ih.2).1,(step k ih.2).2.1⟩
  exact fun k => ⟨(lim k).1,(lim k).2,(step k (lim k).2).2.2⟩

end SolClass

namespace FormData

lemma time_margin {I : Set ℝ} (hi : IsOpen I) {t s : ℝ} (ht : t ≤ s)
    (h : Icc t s ⊆ I) :
    ∃ a b c d : ℝ, Icc a b ⊆ I ∧ a < c ∧ d < b ∧ Icc t s ⊆ Ioo c d := by
  obtain ⟨l,u,⟨hl,hu⟩,hl'⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (hi.mem_nhds (h (left_mem_Icc.mpr ht)))
  obtain ⟨l',u',⟨h₁,h₂⟩,hu'⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (hi.mem_nhds (h (right_mem_Icc.mpr ht)))
  obtain ⟨a,hal,hat⟩ := exists_between hl
  obtain ⟨b,hbs,hbu⟩ := exists_between h₂
  obtain ⟨c,hac,hct⟩ := exists_between hat
  obtain ⟨d,hsd,hdb⟩ := exists_between hbs
  refine ⟨a,b,c,d,?_,hac,hdb,Icc_subset_Ioo hct hsd⟩
  intro x hx
  rcases le_total x t with hxt|htx
  · exact hl' ⟨hal.trans_le hx.1,hxt.trans_lt hu⟩
  rcases le_total s x with hsx|hxs
  · exact hu' ⟨h₁.trans_le hsx,hx.2.trans_lt hbu⟩
  exact h ⟨htx,hxs⟩

variable [BorelSpace X] [SecondCountableTopology X]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {G : EnergyStructure X} [IsLocallyFiniteMeasure G.μ]
  {D : FormData G.μ F} {S : SolClass X} {r₀ C : ℝ} {I : Set ℝ} {U : Set X}
  {u v : ℝ → X → ℝ}

/-- The integrated equation and a continuous version suffice at every order.
No derivative of the original measurable representative is taken. -/
theorem Weak.time_derivatives (hw : D.Weak I U u) (hi : IsOpen I) (ho : IsOpen U)
    (hc : Compatible G D) (hd : D.IsDirichlet) (hreg : D.AcceptsRegular S)
    (hphi : S.PHI r₀ C) (hC : 1 ≤ C) (hr : 0 < r₀)
    (hv : ContinuousOn (fun q : ℝ × X => v q.1 q.2) (I ×ˢ U))
    (he : ∀ᵐ q ∂((volume : Measure ℝ).prod G.μ).restrict (I ×ˢ U), u q.1 q.2 = v q.1 q.2) :
    ∃ w : ℕ → ℕ → ℝ → X → ℝ,
      (∀ s z r, 0 < r → cyl s z r ⊆ I ×ˢ U →
        ∀ᶠ n in atTop, ∀ k, S.Sol (cyl s z r) (w n k) (w n (k+1))) ∧
      ∀ k : ℕ, ContinuousOn (fun q : ℝ × X => iteratedDeriv k (fun t => v t q.2) q.1) (I ×ˢ U) ∧
      TendstoLocallyUniformlyOn (fun n (q : ℝ × X) => w n k q.1 q.2)
        (fun q => iteratedDeriv k (fun t => v t q.2) q.1) atTop (I ×ˢ U) ∧
      ∀ q ∈ I ×ˢ U, HasDerivAt (iteratedDeriv k (fun t => v t q.2))
        (iteratedDeriv (k+1) (fun t => v t q.2) q.1) q.1 := by
  obtain ⟨w,hl,hw'⟩ := hw.approximants hi ho hv he
  suffices H : ∀ s z r, 0 < r → cyl s z r ⊆ I ×ˢ U →
      ∀ᶠ n in atTop, ∀ k, S.Sol (cyl s z r) (w n k) (w n (k+1)) from
    ⟨w,H,S.time_derivatives hphi hC hr (hi.prod ho) hv hl H⟩
  intro s z r hr hs
  have ht : s-r^2 ≤ s := sub_le_self _ (sq_nonneg _)
  have ht' : Icc (s-r^2) s ⊆ I := fun t h =>
    (hs (show (t,z) ∈ cyl s z r from ⟨h,mem_closedBall_self hr.le⟩)).1
  have hx : closedBall z r ⊆ U := fun x h =>
    (hs (show (s,x) ∈ cyl s z r from ⟨⟨ht,le_rfl⟩,h⟩)).2
  obtain ⟨a,b,c,d,hab,hac,hdb,hcd⟩ := time_margin hi ht ht'
  obtain ⟨ε,hε,hsub⟩ := (isCompact_closedBall z r).exists_cthickening_subset_open ho hx
  let V := thickening ε (closedBall z r)
  have hV : IsOpen V := isOpen_thickening
  have hcl : closure V ⊆ U := (closure_thickening_subset_cthickening _ _).trans hsub
  have hk : IsCompact (cthickening ε (closedBall z r)) := (isCompact_closedBall z r).cthickening
  have hK := hk.of_isClosed_subset isClosed_closure (closure_thickening_subset_cthickening _ _)
  filter_upwards [hw' a b c d hab hac hdb V hV hK hcl] with n hn
  intro k
  apply hreg isOpen_Ioo hV _ _ (prod_mono hcd (self_subset_thickening hε _))
  refine ⟨(hn k).1,⟨fun j => w n (k+j),by simp,rfl,?_⟩,?_⟩
  · intro j
    simpa only [Nat.add_assoc] using (hn (k+j)).2.2
  intro χ L hl hk' hχ
  obtain ⟨g,hg,hg'⟩ := (hn k).2.1.lipschitz_cutoff hc hd hV hl hk' hχ
  exact ⟨g,hg.contDiffOn,hg'⟩

end FormData
end LiYau
