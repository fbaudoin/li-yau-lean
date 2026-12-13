import LiYau.BookWeakCut
import LiYau.BookPairTest

/-! # The L² trace in the half-space integration-by-parts identity -/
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

def edge (z : Base d) : Flat d := toLp 2 (z,0)

def PageSobolev (F : Flat d → ℝ) (D : Flat d → Flat d) : Prop :=
  MemLp F 2 (half d) ∧ MemLp D 2 (half d) ∧
  ∀ φ : Flat d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ upper d →
    ∀ v : Flat d, (∫ x, φ x * inner ℝ (D x) v ∂half d) =
      ∫ x, fderiv ℝ φ x (-v) * F x ∂half d

/-- Weak boundary value, with inward normal coordinate increasing into the page.
Tests may meet the spine. -/
structure HasTrace (F : Flat d → ℝ) (D : Flat d → Flat d) (T : Base d → ℝ) : Prop where
  value : MemLp F 2 (half d)
  gradient : MemLp D 2 (half d)
  trace : MemLp T 2 volume
  parts : ∀ φ : Flat d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∀ v : Flat d,
    (∫ x, φ x * inner ℝ (D x) v ∂half d) =
      (∫ x, fderiv ℝ φ x (-v) * F x ∂half d) - v.snd * ∫ z, φ (edge z) * T z

/-- Common L² boundary trace for all half-space restrictions. -/
def Matching (f : Point N d → ℝ) (G : Point N d → Flat d) :=
  ∃ T : Base d → ℝ, ∀ i : Fin N, HasTrace (f ∘ fold i) (G ∘ fold i) T

theorem HasTrace.sobolev (h : HasTrace F D₀ T) : PageSobolev F D₀ := by
  refine ⟨h.value,h.gradient,fun φ c k s v => ?_⟩
  have b (z : Base d) : φ (edge z) = 0 :=
    image_eq_zero_of_notMem_tsupport (fun i => (lt_irrefl (0:ℝ)) (s i))
  rw [h.parts φ c k v]
  simp [b]

theorem Matching.sobolev (h : Matching f G) (i : Fin N) :
    PageSobolev (f ∘ fold i) (G ∘ fold i) :=
  (h.choose_spec i).sobolev

theorem edge_isometry (d : ℕ) : Isometry (edge (d:=d)) := by
  apply Isometry.of_dist_eq
  intro u v
  simp [edge]

theorem edge_test (c : ContDiff ℝ ∞ φ) (k : HasCompactSupport φ) :
    MemLp (φ ∘ edge) 2 volume := by
  apply (c.continuous.comp (edge_isometry d).continuous).memLp_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact
    ((edge_isometry d).isClosedEmbedding.isCompact_preimage k.isCompact)
  exact fun z i => subset_tsupport φ i

end
end LiYau.Book
