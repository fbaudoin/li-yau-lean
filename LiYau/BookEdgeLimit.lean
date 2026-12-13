import LiYau.BookEdgeCut

/-! # Boundary-layer cancellation for an even extension -/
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

def defect (F : Flat d → ℝ) (P : Flat d → Flat d) (φ : Flat d → ℝ) (v x : Flat d) :=
  φ x * inner ℝ (P x) v - fderiv ℝ φ x (-v) * F x

theorem defect_int {μ : Measure (Flat d)} [IsLocallyFiniteMeasure μ]
    (a : MemLp F 2 μ) (b : MemLp D₀ 2 μ) (c : ContDiff ℝ ∞ φ)
    (k : HasCompactSupport φ) (v : Flat d) :
    Integrable (defect F D₀ φ v) μ ∧ (∫ x, defect F D₀ φ v x ∂μ) =
      (∫ x, φ x * inner ℝ (D₀ x) v ∂μ) - ∫ x, fderiv ℝ φ x (-v) * F x ∂μ := by
  have p : MemLp φ 2 μ := c.continuous.memLp_of_hasCompactSupport k
  have q : MemLp (fun x => fderiv ℝ φ x (-v)) 2 μ := by
    apply ((c.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
    apply HasCompactSupport.of_support_subset_isCompact k.isCompact
    intro x h
    by_contra e
    exact h (by simp [fderiv_of_notMem_tsupport ℝ e])
  have i := p.integrable_mul (b.inner_const (𝕜 := ℝ) v)
  have j := q.integrable_mul a
  exact ⟨i.sub j,integral_sub i j⟩

def doubleDefect (F : Flat d → ℝ) (P : Flat d → Flat d) (φ : Flat d → ℝ) (v x : Flat d) :=
  defect F P φ v x + defect F P (φ ∘ mirror) (mirror v) x

def cutDefect (F : Flat d → ℝ) (P : Flat d → Flat d) (φ : Flat d → ℝ) (v : Flat d)
    (n : ℕ) (x : Flat d) :=
  defect F P (edgeCut n * φ) v x + defect F P (edgeCut n * (φ ∘ mirror)) (mirror v) x

theorem cut_identity (F : Flat d → ℝ) (P : Flat d → Flat d)
    (c : ContDiff ℝ ∞ φ) (k : HasCompactSupport φ) (v : Flat d) (n : ℕ) (x : Flat d) :
    cutDefect F P φ v n x = edgeCut n x * doubleDefect F P φ v x -
      fderiv ℝ (edgeCut n) x (-v) * (φ x - φ (mirror x)) * F x := by
  have a := (edgeCut_smooth (d := d) n).differentiable (by simp) x
  have b := c.differentiable (by simp) x
  have r := (flip_test c k).1.differentiable (by simp) x
  have e : fderiv ℝ (edgeCut n) x (-mirror v) = -fderiv ℝ (edgeCut n) x (-v) := by
    rw [edgeCut_deriv,edgeCut_deriv]
    simp
  unfold cutDefect doubleDefect defect
  rw [fderiv_mul a b,fderiv_mul a r]
  have app (a b : ℝ) (p q : Flat d →L[ℝ] ℝ) (w : Flat d) :
      (a • p + b • q) w = a * p w + b * q w := rfl
  simp only [app,Pi.mul_apply,Function.comp_apply,e]
  ring


theorem PageSobolev.cut (h : PageSobolev F D₀) (c : ContDiff ℝ ∞ φ)
    (k : HasCompactSupport φ) (v : Flat d) (n : ℕ) :
    Integrable (defect F D₀ (edgeCut n * φ) v) (half d) ∧
      (∫ x, defect F D₀ (edgeCut n * φ) v x ∂half d) = 0 := by
  have b : ContDiff ℝ ∞ (edgeCut n * φ) := (edgeCut_smooth n).mul c
  have a := defect_int h.1 h.2.1 b k.mul_left v
  refine ⟨a.1,?_⟩
  rw [a.2,h.2.2 _ b k.mul_left _ v,sub_self]
  exact Subset.trans tsupport_mul_subset_left (edgeCut_support n)

theorem PageSobolev.cut_zero (h : PageSobolev F D₀) (c : ContDiff ℝ ∞ φ)
    (k : HasCompactSupport φ) (v : Flat d) (n : ℕ) :
    Integrable (cutDefect F D₀ φ v n) (half d) ∧
      (∫ x, cutDefect F D₀ φ v n x ∂half d) = 0 := by
  obtain ⟨p,q⟩ := flip_test c k
  obtain ⟨a,b⟩ := h.cut c k v n
  obtain ⟨r,s⟩ := h.cut p q (mirror v) n
  refine ⟨a.add r,?_⟩
  unfold cutDefect
  rw [integral_add a r,b,s,zero_add]


theorem edge_dom (h : MemLp F 2 (half d)) (c : ContDiff ℝ ∞ φ)
    (k : HasCompactSupport φ) (v : Flat d) :
    ∃ B : Flat d → ℝ, Integrable B (half d) ∧ ∀ (n : ℕ) (x : Flat d),
      ‖fderiv ℝ (edgeCut n) x (-v) * (φ x - φ (mirror x)) * F x‖ ≤ B x := by
  obtain ⟨K,l⟩ := c.lipschitzWith_of_hasCompactSupport k (by simp)
  obtain ⟨C,p,e⟩ := edgeCut_rate (-v)
  let S := tsupport (φ - φ ∘ mirror)
  have m : IsCompact S := (k.sub (flip_test c k).2).isCompact
  have b : MemLp (S.indicator (fun _ => 2 * K * C)) 2 (half d) :=
    memLp_indicator_const _ m.measurableSet.nullMeasurableSet _ (.inr m.measure_lt_top.ne)
  refine ⟨_,b.integrable_mul h.norm,fun n x => ?_⟩
  rw [Pi.mul_apply,norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  by_cases a : x ∈ S
  · rw [indicator_of_mem a,Real.norm_eq_abs,abs_mul]
    refine (mul_le_mul_of_nonneg_left (mirror_estimate l x) (abs_nonneg _)).trans ?_
    convert mul_le_mul_of_nonneg_left (e n x) (show (0:ℝ) ≤ 2*K by positivity) using 1
    ring
  have r : φ x - φ (mirror x) = 0 := image_eq_zero_of_notMem_tsupport (f := φ - φ ∘ mirror) a
  rw [indicator_of_notMem a,r,mul_zero,norm_zero]

theorem PageSobolev.double_zero (h : PageSobolev F D₀) (c : ContDiff ℝ ∞ φ)
    (k : HasCompactSupport φ) (v : Flat d) :
    (∫ x, doubleDefect F D₀ φ v x ∂half d) = 0 := by
  obtain ⟨p,q⟩ := flip_test c k
  have i : Integrable (doubleDefect F D₀ φ v) (half d) :=
    (defect_int h.1 h.2.1 c k v).1.add (defect_int h.1 h.2.1 p q (mirror v)).1
  obtain ⟨B,m,l⟩ := edge_dom h.1 c k v
  apply tendsto_nhds_unique (f := fun n => ∫ x, cutDefect F D₀ φ v n x ∂half d) (l := atTop)
  · apply tendsto_integral_filter_of_dominated_convergence _
      (Eventually.of_forall fun n => (h.cut_zero c k v n).1.aestronglyMeasurable) _ (i.norm.add m)
    · filter_upwards [ae_restrict_mem (upper_open d).measurableSet] with x a
      apply tendsto_const_nhds.congr'
      filter_upwards [edgeCut_late a] with n e
      rw [cut_identity F D₀ c k,e.self_of_nhds,e.fderiv_eq]
      simp
    filter_upwards with n
    filter_upwards with x
    rw [cut_identity F D₀ c k]
    apply (norm_sub_le _ _).trans
    apply add_le_add _ (l n x)
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (edgeCut_bound n x)
  exact tendsto_const_nhds.congr fun n => (h.cut_zero c k v n).2.symm

end
end LiYau.Book
