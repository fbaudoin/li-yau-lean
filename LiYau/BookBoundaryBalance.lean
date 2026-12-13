import LiYau.BookBoundaryAxes

/-! # Recovering the interior operator and the transmission law from all form tests -/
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

theorem trace_zero (d : ℕ) :
    HasTrace (⇑(0 : U d)) (⇑(0 : P d)) (⇑(0 : Z d)) := by
  apply trace_iff.mpr
  intros
  simp

theorem interior_zero (h : ∀ (b : U d) (q : P d),
    HasTrace b q (⇑(0 : Z d)) → inner ℝ a b = 0) : a = 0 := by
  apply Lp.ext
  apply EventuallyEq.trans _ (Lp.coeFn_zero _ _ _).symm
  have l := (Lp.memLp a).locallyIntegrable (by norm_num)
  have e : ∀ᵐ x ∂half d, x ∈ upper d → a x = 0 := by
    apply (upper_open d).ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (l.locallyIntegrableOn (upper d))
    intro φ c k s
    obtain ⟨b,q,y,u,v,r⟩ := smooth_test c k
    have m : Smooth b q 0 := by
      refine ⟨φ,c,k,u,v,(Lp.coeFn_zero _ _ _).trans ?_⟩
      filter_upwards with z
      exact (image_eq_zero_of_notMem_tsupport (f := φ) (x := edge z)
        (fun i => (lt_irrefl (0:ℝ)) (s i))).symm
    refine Eq.trans ?_ (h b q m.trace)
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [u] with z j
    rw [j,Real.inner_apply,smul_eq_mul,mul_comm]
  filter_upwards [e,ae_restrict_mem (upper_open d).measurableSet] with x p q
  exact p q

theorem spine_zero (h : ∀ (b : U d) (q : P d) (y : Z d),
    HasTrace b q y → inner ℝ z y = 0) : z = 0 := by
  apply edgePair_ext
  intro φ c k
  obtain ⟨b,q,y,u,v,r⟩ := smooth_test c k
  have m : Smooth b q y := ⟨φ,c,k,u,v,r⟩
  have e : (edge_test c k).toLp _ = y :=
    Lp.ext ((edge_test c k).coeFn_toLp.trans r.symm)
  rw [map_zero,edgePair,innerSL_apply_apply,e,real_inner_comm,h b q y m.trace]

variable [NeZero N]
theorem balance {w : Space N d} {g : H N d}
    {Q : Fin N → Axis d → P d} {T : Fin N → Axis d → Z d}
    (h : ∀ a, (form N d).energy w a = inner ℝ g (value N d a))
    (m : ∀ i, Hessian (pull i (slopeL N d w)) (Q i) (T i))
    {A : Fin N → U d} {B : Fin N → P d} (l : ∀ i, HasTrace (A i) (B i) z) :
    (∑ i, inner ℝ (pull i g + lap (Q i)) (A i)) = -inner ℝ (∑ i, outgoing (T i)) z := by
  obtain ⟨a,e⟩ := glue l
  have r := h a
  rw [pairing,page_inner,page_inner] at r
  simp_rw [fun i => (e i).1,fun i => (e i).2] at r
  simp only [inner_add_left,Finset.sum_add_distrib,← r,sum_inner]
  rw [← Finset.sum_add_distrib,← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => (m i).green (l i)


theorem transmission {w : Space N d} {g : H N d}
    {Q : Fin N → Axis d → P d} {T : Fin N → Axis d → Z d}
    (h : ∀ a, (form N d).energy w a = inner ℝ g (value N d a))
    (m : ∀ i, Hessian (pull i (slopeL N d w)) (Q i) (T i)) :
    (∀ i, pull i g = -lap (Q i)) ∧ ∑ i, outgoing (T i) = 0 := by
  have r (i : Fin N) : pull i g + lap (Q i) = 0 := by
    apply interior_zero
    intro b q l
    have e := balance h m (A := fun j => if i = j then b else 0)
      (B := fun j => if i = j then q else 0) (z := 0)
      (fun j => by split; exact l; exact trace_zero _)
    rw [Finset.sum_eq_single i] at e
    · simpa using e
    · intro j _ n
      simp [Ne.symm n]
    simp
  refine ⟨fun i => eq_neg_of_add_eq_zero_left (r i),?_⟩
  apply spine_zero
  intro b q y t
  have e := balance h m (A := fun _ => b) (B := fun _ => q) (z := y) (fun _ => t)
  simpa [r] using e.symm

end Boundary

end
end LiYau.Book
