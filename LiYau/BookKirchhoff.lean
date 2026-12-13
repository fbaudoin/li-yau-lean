import LiYau.BookBoundaryBalance
import LiYau.BookOperator

/-! # The operator domain and the Kirchhoff transmission condition -/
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

variable [NeZero N]
theorem energy_of_transmission {w : Space N d} {g : H N d}
    {Q : Fin N → Axis d → P d} {T : Fin N → Axis d → Z d}
    (m : ∀ i, Hessian (pull i (slopeL N d w)) (Q i) (T i))
    (h : ∀ i, pull i g = -lap (Q i)) (s : ∑ i, outgoing (T i) = 0)
    (a : Space N d) : (form N d).energy w a = inner ℝ g (value N d a) := by
  rw [pairing,page_inner,page_inner]
  simp only [h,inner_neg_left,Finset.sum_neg_distrib]
  apply eq_neg_iff_add_eq_zero.mpr
  rw [← Finset.sum_add_distrib]
  simp_rw [fun i => (m i).green (traceValue_page a i)]
  rw [Finset.sum_neg_distrib,← sum_inner,s,inner_zero_left,neg_zero]

/-- Pagewise weak first derivatives with common trace, second derivatives in L²,
the negative page Laplacian, and zero sum of the outgoing normal traces.
The sign corresponds to the nonnegative operator associated with the form. -/
def Kirchhoff (f g : H N d) : Prop :=
  ∃ (p : Fin N → P d) (z : Z d) (Q : Fin N → Axis d → P d) (T : Fin N → Axis d → Z d),
    (∀ i, HasTrace (pull i f) (p i) z) ∧ (∀ i, Hessian (p i) (Q i) (T i)) ∧
    (∀ i, pull i g = -lap (Q i)) ∧ ∑ i, outgoing (T i) = 0

omit [NeZero N] in
theorem pull_ext {f g : H N d} (e : ∀ i, pull i f = pull i g) : f = g := by
  apply Lp.ext
  apply pages_ae.mpr
  intro i
  exact (pull_ae i f).symm.trans (by rw [e]; exact pull_ae i g)

/-- Exact generator characterization, including regularity in the necessary direction. -/
theorem kirchhoff_iff {f g : H N d} :
    (form N d).HasOperator f g ↔ Kirchhoff f g := by
  constructor
  · rintro ⟨w,rfl,h⟩
    choose Q T m using fun i k => page_regular h i (axes d k)
    exact ⟨_,_,Q,T,traceValue_page w,m,transmission h m⟩
  rintro ⟨p,z,Q,T,l,m,h,s⟩
  obtain ⟨w,e⟩ := glue (A := fun i => pull i f) l
  refine ⟨w,pull_ext (fun i => (e i).1),energy_of_transmission (Q := Q) (T := T) ?_ h s⟩
  intro i
  rw [(e i).2]
  exact m i


omit [NeZero N] in
theorem assemble (A : Fin N → U d) : ∃ f : H N d, ∀ i, pull i f = A i := by
  let g (x : Point N d) := A x.idx x.flat
  have m : Measurable g :=
    (measurable_from_prod_countable_left (f := fun z : Flat d × Fin N => A z.2 z.1)
      (fun i => (Lp.stronglyMeasurable (A i)).measurable)).comp
      (flat_lip.continuous.measurable.prodMk idx_measurable)
  have e (i : Fin N) : g ∘ fold i =ᵐ[half d] ⇑(A i) := by
    filter_upwards [ae_restrict_mem (upper_open d).measurableSet] with x u
    simp [g,fold_open i u,fold_mem i (show 0 < x.snd from u).le]
  have r := pages_mem m.aestronglyMeasurable (fun i => (Lp.memLp (A i)).ae_eq (e i).symm)
  refine ⟨r.toLp _,fun i => Lp.ext ?_⟩
  exact (pull_ae i _).trans (EventuallyEq.trans (pages_ae.mp r.coeFn_toLp i) (e i))

theorem domain_iff (f : H N d) :
    (∃ g, (form N d).HasOperator f g) ↔
      ∃ (p : Fin N → P d) (z : Z d) (Q : Fin N → Axis d → P d) (T : Fin N → Axis d → Z d),
        (∀ i, HasTrace (pull i f) (p i) z) ∧ (∀ i, Hessian (p i) (Q i) (T i)) ∧
        ∑ i, outgoing (T i) = 0 := by
  constructor
  · rintro ⟨g,h⟩
    obtain ⟨p,z,Q,T,l,m,_,s⟩ := kirchhoff_iff.mp h
    exact ⟨p,z,Q,T,l,m,s⟩
  rintro ⟨p,z,Q,T,l,m,s⟩
  obtain ⟨g,e⟩ := assemble (fun i => -lap (Q i))
  exact ⟨g,kirchhoff_iff.mpr ⟨p,z,Q,T,l,m,e,s⟩⟩

end Boundary

end
end LiYau.Book
