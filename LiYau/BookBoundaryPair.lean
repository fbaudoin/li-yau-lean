import LiYau.BookTraceUnique
import LiYau.BookWeakPairing

/-! # L² pairings for traces of first derivatives -/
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
abbrev U (d : ℕ) := Lp ℝ 2 (half d)
abbrev P (d : ℕ) := Lp (Flat d) 2 (half d)
abbrev Z (d : ℕ) := Lp ℝ 2 (volume : Measure (Base d))
variable {a b : U d} {p q : P d} {z y : Z d}

def dir (v : Flat d) : P d →L[ℝ] U d := (innerSL ℝ v).compLpL 2 (half d)

theorem dir_ae (v : Flat d) (h : ⇑p =ᵐ[half d] D₀) :
    ⇑(dir v p) =ᵐ[half d] fun x => inner ℝ (D₀ x) v := by
  apply (ContinuousLinearMap.coeFn_compLpL (innerSL ℝ v) p).trans
  filter_upwards [h] with x e
  rw [e,innerSL_apply_apply,real_inner_comm]

def Smooth (a : U d) (p : P d) (z : Z d) : Prop :=
  ∃ φ : Flat d → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
    ⇑a =ᵐ[half d] φ ∧ ⇑p =ᵐ[half d] gradient φ ∧ ⇑z =ᵐ[σ] φ ∘ edge

theorem Smooth.trace (h : Smooth a p z) : HasTrace a p z := by
  obtain ⟨φ,c,k,e,r,s⟩ := h
  obtain ⟨K,l⟩ := c.lipschitzWith_of_hasCompactSupport k (by simp)
  exact (lip_trace l k).congr e r s

theorem smooth_test (c : ContDiff ℝ ∞ φ) (k : HasCompactSupport φ) :
    ∃ (a : U d) (p : P d) (z : Z d), ⇑a =ᵐ[half d] φ ∧
      ⇑p =ᵐ[half d] gradient φ ∧ ⇑z =ᵐ[σ] φ ∘ edge := by
  obtain ⟨K,l⟩ := c.lipschitzWith_of_hasCompactSupport k (by simp)
  have h := lip_trace l k
  exact ⟨_,_,_,h.value.coeFn_toLp,h.gradient.coeFn_toLp,h.trace.coeFn_toLp⟩

theorem trace_pair (v : Flat d) (c : ContDiff ℝ ∞ φ)
    (e : ⇑b =ᵐ[half d] φ) (r : ⇑q =ᵐ[half d] gradient φ) (s : ⇑y =ᵐ[σ] φ ∘ edge) :
    (inner ℝ (dir v p) b + inner ℝ a (dir v q) = -v.snd * inner ℝ z y) ↔
      (∫ x, φ x * inner ℝ (p x) v ∂half d) =
      (∫ x, fderiv ℝ φ x (-v) * a x ∂half d) - v.snd * ∫ w, φ (edge w) * z w := by
  have i : inner ℝ (dir v p) b = ∫ x, φ x * inner ℝ (p x) v ∂half d := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [e,dir_ae v (p := p) EventuallyEq.rfl] with x u w
    rw [w,u,Real.inner_apply,mul_comm]
  have j : inner ℝ a (dir v q) = -(∫ x, fderiv ℝ φ x (-v) * a x ∂half d) := by
    rw [L2.inner_def,← integral_neg]
    apply integral_congr_ae
    filter_upwards [dir_ae v r] with x h
    have d := c.differentiable (by simp) x
    rw [h,Real.inner_apply,grad_line d,d.lineDeriv_eq_fderiv,map_neg]; ring
  have l : inner ℝ z y = ∫ w, φ (edge w) * z w := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [s] with x u
    rw [u,Real.inner_apply,Function.comp_apply,mul_comm]
  rw [i,j,l]
  constructor <;> intro H <;> linarith


theorem trace_iff :
    HasTrace a p z ↔ ∀ (b : U d) (q : P d) (y : Z d), Smooth b q y → ∀ v : Flat d,
      inner ℝ (dir v p) b + inner ℝ a (dir v q) = -v.snd * inner ℝ z y := by
  constructor
  · rintro h b q y ⟨φ,c,k,e,r,s⟩ v
    exact (trace_pair v c e r s).mpr (h.parts φ c k v)
  intro h
  refine ⟨Lp.memLp _,Lp.memLp _,Lp.memLp _,fun φ c k v => ?_⟩
  obtain ⟨b,q,y,e,r,s⟩ := smooth_test c k
  exact (trace_pair v c e r s).mp (h b q y ⟨φ,c,k,e,r,s⟩ v)

theorem trace_sum {ι : Type*} [Fintype ι] (w : ι → ℝ)
    {A : ι → U d} {B : ι → P d} {C : ι → Z d}
    (h : ∀ i, HasTrace (A i) (B i) (C i)) :
    HasTrace (⇑(∑ i, w i • A i)) (⇑(∑ i, w i • B i)) (⇑(∑ i, w i • C i)) := by
  apply trace_iff.mpr
  intro b q y m v
  rw [map_sum,sum_inner,sum_inner,sum_inner,← Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,real_inner_smul_left,real_inner_smul_left,real_inner_smul_left,
    ← mul_add,trace_iff.mp (h i) b q y m v]
  ring

end Boundary

end
end LiYau.Book
