import LiYau.BookBoundaryDense

/-! # Boundary data and the action of the reflected test matrix -/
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

theorem glue [NeZero N] {A : Fin N → U d} {B : Fin N → P d}
    (h : ∀ i, HasTrace (A i) (B i) z) :
    ∃ w : Space N d, ∀ i, pull i (value N d w) = A i ∧ pull i (slopeL N d w) = B i := by
  let f (x : Point N d) := A x.idx x.flat
  let g (x : Point N d) := B x.idx x.flat
  have l (i : Fin N) : f ∘ fold i =ᵐ[half d] ⇑(A i) := by
    filter_upwards [ae_restrict_mem (upper_open d).measurableSet] with x u
    simp [f,fold_open i u,fold_mem i (show 0 < x.snd from u).le]
  have r (i : Fin N) : g ∘ fold i =ᵐ[half d] ⇑(B i) := by
    filter_upwards [ae_restrict_mem (upper_open d).measurableSet] with x u
    simp [g,fold_open i u,fold_mem i (show 0 < x.snd from u).le]
  have m : Matching f g := ⟨z,fun i => (h i).congr (l i) (r i) EventuallyEq.rfl⟩
  obtain ⟨w,e,s⟩ := m.domain
  refine ⟨w,fun i => ⟨Lp.ext ?_,Lp.ext ?_⟩⟩
  · exact (pull_ae i _).trans (EventuallyEq.trans (pages_ae.mp e i) (l i))
  exact (pull_ae i _).trans (EventuallyEq.trans (pages_ae.mp s i) (r i))

theorem face_traces {u : Lp ℝ 2 τ} {G : Lp (Flat d) 2 τ}
    (h : (u,G) ∈ Sobolev.TestPairs (Flat d)) :
    ∃ z : Z d, HasTrace (topHalf d u) (topHalf d G) z ∧
      HasTrace (botHalf d u) (botGrad d G) z := by
  obtain ⟨φ,c,k,e,r⟩ := h
  obtain ⟨p,q⟩ := flip_test c k
  refine ⟨(edge_test c k).toLp _,Smooth.trace ⟨φ,c,k,topHalf_ae e,topHalf_ae r,
    (edge_test c k).coeFn_toLp⟩,Smooth.trace ⟨_,p,q,botHalf_ae e,?_,?_⟩⟩
  · apply (botGrad_ae r).trans
    filter_upwards with x
    exact (grad_reflected (v := x) (c.differentiable (by simp) _)).symm
  apply (edge_test c k).coeFn_toLp.trans
  filter_upwards with x
  simp only [Function.comp_apply,mirror_fixed (u := edge x) rfl]

theorem trace_mix (h : HasTrace a p z) (m : HasTrace b q z) (r s : ℝ) :
    HasTrace (⇑(r • a + s • b)) (⇑(r • p + s • q)) (⇑((r+s) • z)) := by
  apply trace_iff.mpr
  intro u w t l v
  simp only [map_add,map_smul,inner_add_left,real_inner_smul_left]
  linear_combination r * trace_iff.mp h u w t l v + s * trace_iff.mp m u w t l v

theorem reflected_test [NeZero N] (i : Fin N) {u : Lp ℝ 2 τ} {G : Lp (Flat d) 2 τ}
    (h : (u,G) ∈ Sobolev.TestPairs (Flat d)) :
    ∃ w : Space N d, ∀ j, pull j (value N d w) =
        eye i j • topHalf d u + R i j • botHalf d u ∧
      pull j (slopeL N d w) = eye i j • topHalf d G + R i j • botGrad d G := by
  obtain ⟨z,a,b⟩ := face_traces h
  apply glue (z := (2/(N:ℝ)) • z)
  intro j
  have e := trace_mix a b (eye i j) (R i j)
  rwa [show eye i j + R i j = 2/(N:ℝ) by unfold eye R;ring] at e

end Boundary

end
end LiYau.Book
