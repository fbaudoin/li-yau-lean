import LiYau.BookBoundaryDense
import LiYau.CutTransition

/-! # Interior cutoffs with controlled normal derivatives near the spine -/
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

open LiYau.Interval
def edgeCut (n : ℕ) (u : Flat d) := transition ((n:ℝ) * u.snd)

theorem transition_all : ContDiff ℝ ∞ transition :=
  Real.smoothTransition.contDiff.comp (f := fun t : ℝ => 2*t-1/2) (by fun_prop)

theorem edgeCut_smooth (n : ℕ) : ContDiff ℝ ∞ (edgeCut (d := d) n) :=
  transition_all.comp (contDiff_const.mul (sndL 2 ℝ (Base d) ℝ).contDiff)

theorem edgeCut_support (n : ℕ) : tsupport (edgeCut (d := d) n) ⊆ upper d := by
  let l (x : Flat d) := (n:ℝ) * x.snd
  have c : Continuous l := continuous_const.mul snd_lip.continuous
  apply subset_trans (b := {x | 1/4 ≤ l x})
  · apply closure_minimal _ (isClosed_le continuous_const c)
    intro x h
    exact le_of_not_gt fun i => h (transition_zero i.le)
  intro x h
  change 1/4 ≤ (n:ℝ)*x.snd at h
  change 0 < x.snd
  by_contra! e
  linarith [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) n) e]

theorem edgeCut_bound (n : ℕ) (x : Flat d) : ‖edgeCut n x‖ ≤ 1 := by
  unfold edgeCut transition
  rw [Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
  exact Real.smoothTransition.le_one _

theorem edgeCut_late (i : u ∈ upper d) : ∀ᶠ n in atTop, edgeCut n =ᶠ[𝓝 u] 1 := by
  have t := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [t.eventually (eventually_gt_atTop ((3/4)/u.snd))] with n b
  have l := (div_lt_iff₀ (show 0 < u.snd from i)).mp b
  have k : Continuous (fun x : Flat d => (n:ℝ)*x.snd) := continuous_const.mul snd_lip.continuous
  filter_upwards [(k.tendsto u).eventually (lt_mem_nhds l)] with x e
  exact transition_one (le_of_lt e)

private theorem scalar_cut_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℝ) (x v : E) :
    fderiv ℝ (transition ∘ L) x v = deriv transition (L x) * L v := by
  have h := (transition_all.differentiable (by simp) (L x)).hasDerivAt.comp_hasFDerivAt x
    L.hasFDerivAt
  rw [h.fderiv]
  rfl

theorem edgeCut_deriv (n : ℕ) (x v : Flat d) :
    fderiv ℝ (edgeCut n) x v = deriv transition ((n:ℝ)*x.snd) * ((n:ℝ)*v.snd) := by
  let L := (n:ℝ) • sndL 2 ℝ (Base d) ℝ
  exact scalar_cut_deriv L x v


theorem edgeCut_rate (v : Flat d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (x : Flat d),
      |fderiv ℝ (edgeCut n) x v| * |x.snd| ≤ C := by
  have k : HasCompactSupport (deriv transition * (fun t : ℝ => t)) :=
    transition_compact.mul_right
  obtain ⟨C,h⟩ := k.exists_bound_of_continuous
    ((transition_all.continuous_deriv (by simp)).mul continuous_id)
  refine ⟨|C| * |v.snd|,by positivity,fun n x => ?_⟩
  have e := (h ((n:ℝ)*x.snd)).trans (le_abs_self _)
  rw [Pi.mul_apply,Real.norm_eq_abs,abs_mul,abs_mul] at e
  rw [edgeCut_deriv,abs_mul,abs_mul]
  convert mul_le_mul_of_nonneg_right e (abs_nonneg v.snd) using 1
  ring

theorem mirror_estimate (l : LipschitzWith K φ) (x : Flat d) :
    |φ x - φ (mirror x)| ≤ 2 * K * |x.snd| := by
  have e : dist x (mirror x) = 2 * |x.snd| := by
    rw [prod_dist_eq_of_L2,mirror_fst,mirror_snd,dist_self,Real.dist_eq,sub_neg_eq_add,← two_mul]
    simp
  rw [← Real.dist_eq]
  exact (l.dist_le_mul x _).trans_eq (by rw [e]; ring)

end
end LiYau.Book
