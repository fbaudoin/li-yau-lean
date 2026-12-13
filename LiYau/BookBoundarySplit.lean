import LiYau.BookBoundaryLift

/-! # Splitting Hilbert pairings across pages and reflected half-spaces -/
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

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem page_inner (A B : Lp E 2 (μ N d)) :
    inner ℝ A B = ∑ i, inner ℝ (pull i A) (pull i B) := by
  rw [L2.inner_def,pages_integral (L2.integrable_inner A B)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [pull_ae i A,pull_ae i B] with x e f
  rw [e,f];rfl

theorem half_inner (A B : Lp E 2 τ) :
    inner ℝ A B = inner ℝ (topHalf d A) (topHalf d B) + inner ℝ (botHalf d A) (botHalf d B) := by
  rw [L2.inner_def,halves (L2.integrable_inner A B),L2.inner_def,L2.inner_def]
  congr 1
  · apply integral_congr_ae
    filter_upwards [topHalf_ae (a := A) EventuallyEq.rfl,topHalf_ae (a := B) EventuallyEq.rfl]
      with x e f
    rw [e,f]
  apply integral_congr_ae
  filter_upwards [botHalf_ae (a := A) EventuallyEq.rfl,botHalf_ae (a := B) EventuallyEq.rfl]
    with x e f
  rw [e,f]; rfl

theorem half_gradient (A B : Lp (Flat d) 2 τ) :
    inner ℝ A B = inner ℝ (topHalf d A) (topHalf d B) + inner ℝ (botGrad d A) (botGrad d B) := by
  rw [half_inner]
  congr 1
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [botHalf_ae (a := A) EventuallyEq.rfl,botHalf_ae (a := B) EventuallyEq.rfl,
    botGrad_ae (a := A) EventuallyEq.rfl,botGrad_ae (a := B) EventuallyEq.rfl] with x e f u v
  rw [e,f,u,v]
  exact ((reflection d).inner_map_map _ _).symm

theorem matrix_pair (i : Fin N) (A : Fin N → E) (x y : E) :
    inner ℝ (A i) x + inner ℝ (∑ j, R i j • A j) y =
      ∑ j, inner ℝ (A j) (eye i j • x + R i j • y) := by
  simp only [inner_add_right,real_inner_smul_right,Finset.sum_add_distrib,sum_inner,
    real_inner_smul_left]
  simp [eye,ite_mul]


theorem full_source (a b : U d) : ∃ f : Lp ℝ 2 τ, topHalf d f = a ∧ botHalf d f = b := by
  obtain ⟨u,h,l,r⟩ := splice (Lp.memLp a) (Lp.memLp b)
  exact ⟨_,Lp.ext ((topHalf_ae h.coeFn_toLp).trans l),Lp.ext ((botHalf_ae h.coeFn_toLp).trans r)⟩

theorem full_value (h : HasTrace a p z) (m : HasTrace b q z) :
    ∃ (f : Lp ℝ 2 τ) (G : Lp (Flat d) 2 τ), (f,G) ∈ closure (Sobolev.TestPairs (Flat d)) ∧
      topHalf d f = a ∧ botHalf d f = b ∧ topHalf d G = p ∧ botGrad d G = q := by
  obtain ⟨u,P,l,r,w,e,t,s,k⟩ := h.join m
  refine ⟨_,_,w.approx l r,Lp.ext ((topHalf_ae l.coeFn_toLp).trans e),
    Lp.ext ((botHalf_ae l.coeFn_toLp).trans s),Lp.ext ((topHalf_ae r.coeFn_toLp).trans t),Lp.ext ?_⟩
  apply (botGrad_ae r.coeFn_toLp).trans
  filter_upwards [k] with x j
  rw [Function.comp_apply,j,Function.comp_apply,mirror_mirror]

end Boundary

end
end LiYau.Book
