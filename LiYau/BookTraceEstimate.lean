import LiYau.BookTraceCore
import LiYau.BookPageLimit

/-! # Trace control by the form graph norm on the book -/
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

variable [NeZero N]
def spinePoint (z : Base d) : Point N d := fold 0 (edge z)

theorem fold_edge (i : Fin N) (z : Base d) : fold i (edge z) = spinePoint z := by
  apply view_injective
  ext1 j
  have e : (edge z).snd = 0 := rfl
  simp [spinePoint,fold,pair_pos _ _ e.ge,put_view,mirror_fixed e]

theorem HasTrace.congr {U : Flat d → ℝ} {P : Flat d → Flat d} {S : Base d → ℝ}
    (h : HasTrace F D₀ T) (a : U =ᵐ[half d] F) (b : P =ᵐ[half d] D₀)
    (e : S =ᵐ[σ] T) : HasTrace U P S := by
  refine ⟨h.value.ae_eq a.symm,h.gradient.ae_eq b.symm,h.trace.ae_eq e.symm,fun φ c k v => ?_⟩
  refine Eq.trans (integral_congr_ae ?_) ((h.parts φ c k v).trans ?_)
  · filter_upwards [b] with x r
    rw [r]
  congr 1
  · apply integral_congr_ae
    filter_upwards [a] with x r
    rw [r]
  congr 1
  apply integral_congr_ae
  filter_upwards [e] with x r
  rw [r]

theorem core_page {a : Space N d} (h : a.val ∈ core N d) (c : Continuous f)
    (e : ⇑(value N d a) =ᵐ[μ N d] f) (i : Fin N) :
    HasTrace (⇑(pull i (value N d a))) (⇑(pull i (slopeL N d a))) (f ∘ spinePoint) := by
  obtain ⟨g,⟨K,l⟩,k,(r : ⇑(value N d a) =ᵐ[μ N d] g),
    (s : ⇑(slopeL N d a) =ᵐ[μ N d] grad g)⟩ := h
  have q := Measure.eq_of_ae_eq (e.symm.trans r) c l.continuous
  subst g
  apply (lip_trace (l.comp (pair_lip i i)) (pair_compact i i k)).congr
  · exact (pull_ae i _).trans (pages_ae.mp r i)
  · apply (pull_ae i _).trans
    filter_upwards [pages_ae.mp s i,ae_restrict_mem (upper_open d).measurableSet] with x u v
    exact u.trans (grad_fold f i v)
  filter_upwards with z
  exact congrArg f (fold_edge i z).symm

theorem norm_sq_ae {X E : Type} [MeasurableSpace X] {ν : Measure X}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {a : Lp E 2 ν} {u : X → E} (h : ⇑a =ᵐ[ν] u) :
    ‖a‖^2 = ∫ x, ‖u x‖^2 ∂ν := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [h] with x e
  rw [e,real_inner_self_eq_norm_sq]


theorem core_bound {a : Space N d} {u : Lp ℝ 2 σ} (h : a.val ∈ core N d)
    (c : Continuous f) (e : ⇑(value N d a) =ᵐ[μ N d] f)
    (r : ⇑u =ᵐ[σ] f ∘ spinePoint) : ‖u‖ ≤ ‖a‖ := by
  obtain ⟨g,⟨K,l⟩,k,(j : ⇑(value N d a) =ᵐ[μ N d] g),
    (s : ⇑(slopeL N d a) =ᵐ[μ N d] grad g)⟩ := h
  have q := Measure.eq_of_ae_eq (e.symm.trans j) c l.continuous
  subst g
  have m : ⇑(pull 0 (value N d a)) =ᵐ[half d] f ∘ pair 0 0 :=
    (pull_ae 0 _).trans (pages_ae.mp e 0)
  have n : ⇑(pull 0 (slopeL N d a)) =ᵐ[half d] gradient (f ∘ pair 0 0) := by
    apply (pull_ae 0 _).trans
    filter_upwards [pages_ae.mp s 0,ae_restrict_mem (upper_open d).measurableSet] with x u v
    exact u.trans (grad_fold f 0 v)
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [norm_sq_ae r,graph_norm,energy_self]
  refine (trace_bound (l.comp (pair_lip 0 0)) (pair_compact 0 0 k)).trans ?_
  rw [← norm_sq_ae m,← norm_sq_ae n]
  change _ ≤ ‖value N d a‖^2 + _
  rw [page_norm (value N d a),page_norm (slopeL N d a)]
  exact add_le_add (Finset.single_le_sum (fun i _ => sq_nonneg ‖pull i (value N d a)‖) (Finset.mem_univ (0 : Fin N)))
    (Finset.single_le_sum (fun i _ => sq_nonneg ‖pull i (slopeL N d a)‖) (Finset.mem_univ (0 : Fin N)))


theorem core_dist {a b : Space N d} {u w : Lp ℝ 2 σ}
    (h : a.val ∈ core N d) (k : b.val ∈ core N d)
    (c : Continuous f) (p : Continuous g)
    (e : ⇑(value N d a) =ᵐ[μ N d] f) (j : ⇑(value N d b) =ᵐ[μ N d] g)
    (r : ⇑u =ᵐ[σ] f ∘ spinePoint) (s : ⇑w =ᵐ[σ] g ∘ spinePoint) :
    dist u w ≤ dist a b := by
  rw [dist_eq_norm,dist_eq_norm]
  apply core_bound (a := a-b) ((core N d).sub_mem h k) (c.sub p)
  · rw [map_sub]
    exact (Lp.coeFn_sub _ _).trans (e.sub j)
  exact (Lp.coeFn_sub _ _).trans (r.sub s)

end
end LiYau.Book
