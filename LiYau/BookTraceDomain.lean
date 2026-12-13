import LiYau.BookTraceClosed
import LiYau.BookMatchingDomain

/-! # The Euclidean book domain is exactly the space of pages with a common L² trace -/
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
theorem domain_matching (a : Space N d) (e : ⇑(value N d a) =ᵐ[μ N d] f)
    (r : ⇑(slopeL N d a) =ᵐ[μ N d] G) : Matching f G := by
  obtain ⟨t,_,p⟩ := trace_exists a
  refine ⟨t,fun i => (p i).congr ?_ ?_ EventuallyEq.rfl⟩
  · exact ((pull_ae i _).trans (pages_ae.mp e i)).symm
  exact ((pull_ae i _).trans (pages_ae.mp r i)).symm

/-- Weak derivatives on each open page with a common Green trace characterize
both components of the closed graph, up to equality almost everywhere. -/
theorem matching_iff :
    Matching f G ↔ ∃ w : Space N d,
      ⇑((form N d).j w) =ᵐ[μ N d] f ∧ ⇑(slopeL N d w) =ᵐ[μ N d] G :=
  ⟨Matching.domain,fun ⟨a,e,r⟩ => domain_matching a e r⟩

theorem form_domain_iff :
    (∃ w : Space N d, ⇑((form N d).j w) =ᵐ[μ N d] f) ↔
      ∃ G : Point N d → Flat d, Matching f G := by
  constructor
  · rintro ⟨w,e⟩
    exact ⟨_,domain_matching w e EventuallyEq.rfl⟩
  rintro ⟨G,h⟩
  exact ⟨_,h.domain.choose_spec.1⟩

end
end LiYau.Book
