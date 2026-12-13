import LiYau.BookBoundaryUnfold

/-! # Page Hessians and the outgoing normal derivative -/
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

abbrev Axis (d : ℕ) := Fin (Module.finrank ℝ (Flat d))

def Hessian (p : P d) (Q : Axis d → P d) (t : Axis d → Z d) : Prop :=
  ∀ k, HasTrace (dir (axes d k) p) (Q k) (t k)

def lap (Q : Axis d → P d) : U d := ∑ k, dir (axes d k) (Q k)
def outgoing (t : Axis d → Z d) : Z d := ∑ k, (axes d k).snd • t k

theorem dir_basis (p : P d) (v : Flat d) :
    (∑ k, inner ℝ (axes d k) v • dir (axes d k) p) = dir v p := by
  let L : Flat d →ₗ[ℝ] U d :=
    { toFun := fun w => dir w p
      map_add' := by
        intro a b
        apply Lp.ext
        filter_upwards [dir_ae (a+b) (p := p) EventuallyEq.rfl,dir_ae a (p := p) EventuallyEq.rfl,
          dir_ae b (p := p) EventuallyEq.rfl,Lp.coeFn_add (dir a p) (dir b p)] with x e f g h
        rw [e,h,Pi.add_apply,f,g,inner_add_right]
      map_smul' := by
        intro a b
        apply Lp.ext
        filter_upwards [dir_ae (a • b) (p := p) EventuallyEq.rfl,dir_ae b (p := p) EventuallyEq.rfl,
          Lp.coeFn_smul a (dir b p)] with x e f g
        rw [RingHom.id_apply,e,g,Pi.smul_apply,f,real_inner_smul_right];rfl }
  have m := congrArg L ((axes d).sum_repr v)
  simp only [map_sum,map_smul,OrthonormalBasis.repr_apply_apply] at m
  exact m

theorem normal_inner (v : Flat d) : inner ℝ v (normal d) = v.snd := by
  rw [prod_inner_apply]
  change inner ℝ v.fst 0 + inner ℝ v.snd (1:ℝ) = _
  simp

theorem Hessian.normal_trace {Q : Axis d → P d} {t : Axis d → Z d}
    (h : Hessian p Q t) :
    HasTrace (dir (normal d) p) (⇑(∑ k, (axes d k).snd • Q k)) (outgoing t) := by
  have e := trace_sum (fun k => inner ℝ (axes d k) (normal d))
    (A := fun k => dir (axes d k) p) (B := Q) (C := t) h
  rw [dir_basis] at e
  simp only [normal_inner] at e
  exact e


theorem dir_inner (p q : P d) :
    inner ℝ p q = ∑ k, inner ℝ (dir (axes d k) p) (dir (axes d k) q) := by
  let f (k : Axis d) (x : Flat d) :=
    inner ℝ (dir (axes d k) p x) (dir (axes d k) q x)
  simp_rw [L2.inner_def]
  rw [← integral_finsetSum (f := f) _ (fun k _ => L2.integrable_inner _ _)]
  apply integral_congr_ae
  filter_upwards [ae_all_iff.mpr (fun k => dir_ae (axes d k) (p := p) EventuallyEq.rfl),
    ae_all_iff.mpr (fun k => dir_ae (axes d k) (p := q) EventuallyEq.rfl)] with x e r
  rw [← (axes d).sum_inner_mul_inner]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold f
  rw [e k,r k,Real.inner_apply,real_inner_comm (axes d k) (q x)]

theorem Hessian.green {Q : Axis d → P d} {t : Axis d → Z d}
    (h : Hessian p Q t) (m : HasTrace a q z) :
    inner ℝ p q + inner ℝ (lap Q) a = -inner ℝ (outgoing t) z := by
  rw [dir_inner,lap,outgoing,sum_inner,sum_inner,← Finset.sum_add_distrib,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [add_comm,real_inner_smul_left,← neg_mul]
  exact Boundary.green (h k) m (axes d k)

end Boundary

end
end LiYau.Book
