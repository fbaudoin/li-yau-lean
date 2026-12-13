import LiYau.BookBoundaryContinuity

/-! # Spine values as L² limits of sections of arbitrary weak Sobolev representatives -/
open Set Filter Topology MeasureTheory Metric Real
open scoped ENNReal NNReal
namespace LiYau.Book
noncomputable section
variable {N d : ℕ} {r s t v D A δ : ℝ} {same : Bool}
open WithLp
variable {u v w : Flat d}
variable {i j : Fin N}
variable {x y : Point N d}
variable {f g : Point N d → ℝ} {K L : ℝ≥0}
open scoped ContDiff
variable {G : Point N d → Flat d} {F φ : Flat d → ℝ} {D₀ : Flat d → Flat d}
local notation "τ" => (volume : Measure (Flat d))
local notation "σ" => (volume : Measure (Base d))
variable {T : Base d → ℝ}
namespace Boundary
variable {a b : U d} {p q : P d} {z y : Z d}

open Sobolev
variable {u₀ : Lp ℝ 2 (volume : Measure (Flat d))}
  {P₀ : Lp (Flat d) 2 (volume : Measure (Flat d))}

theorem smooth_slice (c : ContDiff ℝ ∞ φ) (k : HasCompactSupport φ)
    (e : ⇑u₀ =ᵐ[τ] φ) (r : ⇑P₀ =ᵐ[τ] gradient φ) (t : ℝ) :
    ∃ z : Z d, HasTrace (topHalf d (shift (t • normal d) u₀))
      (topHalf d (shift (t • normal d) P₀)) z ∧
        ⇑z =ᵐ[σ] fun x => φ (toLp 2 (x,t)) := by
  let v := t • normal d
  let ψ := fun x => φ (x+v)
  have p : ContDiff ℝ ∞ ψ := c.comp (contDiff_id.add contDiff_const)
  have q : HasCompactSupport ψ := k.comp_homeomorph (Homeomorph.addRight v)
  have a := topHalf_ae (shift_ae (u := u₀) (f := φ) v e)
  have b : ⇑(topHalf d (shift v P₀)) =ᵐ[half d] gradient ψ := by
    apply (topHalf_ae (shift_ae (u := P₀) (f := gradient φ) v r)).trans
    exact Eventually.of_forall fun x => (shifted_gradient c v x).symm
  have s := (edge_test p q).coeFn_toLp
  refine ⟨_,Smooth.trace ⟨ψ,p,q,a,b,s⟩,s.trans ?_⟩
  filter_upwards with x
  change φ (edge x + v) = φ _
  congr 1
  apply ofLp_injective
  simp [v,normal,edge]

theorem slice_rep (h : (u₀,P₀) ∈ closure (TestPairs (Flat d)))
    (e : ⇑u₀ =ᵐ[half d] F) {V : ℝ → Z d}
    (m : ∀ t : ℝ, HasTrace (topHalf d (shift (t • normal d) u₀))
      (topHalf d (shift (t • normal d) P₀)) (V t)) :
    ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), ⇑(V t) =ᵐ[σ] fun x => F (toLp 2 (x,t)) := by
  obtain ⟨p,g,l⟩ := mem_closure_iff_seq_limit.mp h
  choose φ c k a b using (show ∀ n : ℕ, ∃ φ : Flat d → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
    ⇑(p n).1 =ᵐ[τ] φ ∧ ⇑(p n).2 =ᵐ[τ] gradient φ from g)
  obtain ⟨s,j,r⟩ := (tendstoInMeasure_of_tendsto_Lp l.fst_nhds).exists_seq_tendsto_ae
  have y : ∀ᵐ x ∂half d, Tendsto (fun n => φ (s n) x) atTop (𝓝 (F x)) := by
    filter_upwards [ae_restrict_of_ae r,e,ae_restrict_of_ae (ae_all_iff.mpr a)] with x w q z
    rw [← q]
    exact w.congr fun n => z (s n)
  have t := (half_prod d).quasiMeasurePreserving.ae y
  filter_upwards [Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae t)] with t u
  choose Z₀ d₀ f using fun n => smooth_slice (c (s n)) (k (s n)) (a (s n)) (b (s n)) t
  let v := t • normal d
  have q := trace_tendsto d₀ (m t)
    (((topHalf d).continuous.comp (shift v).continuous).continuousAt.tendsto.comp
      (l.fst_nhds.comp j.tendsto_atTop))
    (((topHalf d).continuous.comp (shift v).continuous).continuousAt.tendsto.comp
      (l.snd_nhds.comp j.tendsto_atTop))
  obtain ⟨w,i,W⟩ := (tendstoInMeasure_of_tendsto_Lp q).exists_seq_tendsto_ae
  filter_upwards [u,W,ae_all_iff.mpr f] with x D E R
  exact tendsto_nhds_unique_of_eventuallyEq E (D.comp i.tendsto_atTop)
    (Eventually.of_forall fun n => R (w n))

end Boundary


/-- The height sections have a continuous L² version whose value at zero is the
unique Green trace. This formulation allows arbitrary measurable representatives. -/
theorem PageSobolev.slices (h : PageSobolev F D₀) :
    ∃ V : ℝ → Boundary.Z d, Continuous V ∧ V 0 = h.boundary ∧
      ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), ⇑(V t) =ᵐ[σ] fun x => F (toLp 2 (x,t)) := by
  obtain ⟨u,P,a,b,w,l,r,_⟩ := h.even
  have p := w.approx a b
  obtain ⟨V,c,m⟩ := Boundary.slice_continuous p
  have e := EventuallyEq.trans (ae_restrict_of_ae a.coeFn_toLp) l
  refine ⟨V,c,?_,Boundary.slice_rep p e m⟩
  have t := m 0
  rw [zero_smul,Sobolev.shift_zero,Sobolev.shift_zero] at t
  exact Lp.ext ((t.congr ((topHalf_ae a.coeFn_toLp).trans l).symm
    ((topHalf_ae b.coeFn_toLp).trans r).symm EventuallyEq.rfl).unique h.boundary_spec)

end
end LiYau.Book
