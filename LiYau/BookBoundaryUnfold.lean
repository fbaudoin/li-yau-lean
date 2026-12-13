import LiYau.BookBoundarySplit

/-! # Unfolding the book generator equation into Euclidean energy equations -/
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
theorem unfold_solution {w : Space N d} {g : H N d}
    (h : ∀ a, (form N d).energy w a = inner ℝ g (value N d a)) (i : Fin N) :
    ∃ (u : Lp ℝ 2 τ) (G : Lp (Flat d) 2 τ) (f : Lp ℝ 2 τ),
      (u,G) ∈ closure (Sobolev.TestPairs (Flat d)) ∧ Sobolev.EnergyEquation G f ∧
        topHalf d G = pull i (slopeL N d w) ∧ topHalf d f = pull i g := by
  let A (j : Fin N) := pull j (value N d w)
  let B (j : Fin N) := pull j (slopeL N d w)
  let C (j : Fin N) := pull j g
  have r := trace_sum (R i) (A := A) (B := B) (C := fun _ => traceValue w) (traceValue_page w)
  rw [← Finset.sum_smul,row_sum,one_smul] at r
  obtain ⟨u,G,s,_,_,l,m⟩ := full_value (traceValue_page w i) r
  obtain ⟨f,x,y⟩ := full_source (C i) (∑ j, R i j • C j)
  refine ⟨u,G,f,s,?_,l,x⟩
  intro b q k
  obtain ⟨a,e⟩ := reflected_test i k
  have t := h a
  rw [pairing,page_inner,page_inner] at t
  rw [half_gradient,l,m,half_inner f,x,y,matrix_pair i B,matrix_pair i C]
  refine Eq.trans ?_ (t.trans ?_)
  · exact Finset.sum_congr rfl fun j _ => congrArg (inner ℝ (B j)) (e j).2.symm
  exact Finset.sum_congr rfl fun j _ => congrArg (inner ℝ (C j)) (e j).1

theorem page_regular {w : Space N d} {g : H N d}
    (h : ∀ a, (form N d).energy w a = inner ℝ g (value N d a)) (i : Fin N) (v : Flat d) :
    ∃ (q : P d) (y : Z d), HasTrace (dir v (pull i (slopeL N d w))) q y := by
  obtain ⟨u,G,f,l,m,e,_⟩ := unfold_solution h i
  obtain ⟨Q,_,b⟩ := m.second l v
  obtain ⟨z,t⟩ := full_trace b
  refine ⟨_,z,t.congr ?_ EventuallyEq.rfl EventuallyEq.rfl⟩
  rw [← e]
  exact (dir_ae v (topHalf_ae (a := G) EventuallyEq.rfl)).trans
    (topHalf_ae (Sobolev.component_ae v (u := G) EventuallyEq.rfl)).symm

end Boundary

end
end LiYau.Book
