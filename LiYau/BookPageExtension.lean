import LiYau.BookEdgeLimit

/-! # Even extension and existence of a trace from interior weak derivatives alone -/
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

theorem PageSobolev.even (h : PageSobolev F D₀) :
    ∃ (u : Flat d → ℝ) (P : Flat d → Flat d), MemLp u 2 volume ∧ MemLp P 2 volume ∧
      Sobolev.WeakGradient u P ∧ u =ᵐ[half d] F ∧ P =ᵐ[half d] D₀ ∧
      u ∘ mirror =ᵐ[half d] F ∧ P ∘ mirror =ᵐ[half d] mirror ∘ D₀ := by
  obtain ⟨u,a,l,r⟩ := splice h.1 h.1
  obtain ⟨P,b,m,s⟩ := splice h.2.1 (reflected_mem h.2.1)
  refine ⟨u,P,a,b,?_,l,m,r,s⟩
  intro φ c k v
  obtain ⟨i,e⟩ := defect_int a b c k v
  apply sub_eq_zero.mp
  rw [← e,halves i,← integral_add i.restrict
    (show Integrable (fun x => defect u P φ v (mirror x)) (half d) from (mirror_preserves.integrable_comp_of_integrable i).restrict)]
  refine Eq.trans ?_ (h.double_zero c k v)
  apply integral_congr_ae
  filter_upwards [l,r,m,s] with x u₁ u₂ p₁ p₂
  simp only [Function.comp_apply] at u₂ p₂
  simp only [defect,doubleDefect,Function.comp_apply,u₁,u₂,p₁,p₂,mirror_inner_val,flip_deriv c]

theorem PageSobolev.trace (h : PageSobolev F D₀) :
    ∃ z : Boundary.Z d, HasTrace F D₀ z := by
  obtain ⟨u,P,a,b,w,l,r,_⟩ := h.even
  obtain ⟨A,B,C,m,x,y⟩ := Boundary.full_smooth (w.approx a b)
  obtain ⟨z,t,_⟩ := Boundary.smooth_limit m x y
  exact ⟨z,t.congr ((topHalf_ae a.coeFn_toLp).trans l).symm
    ((topHalf_ae b.coeFn_toLp).trans r).symm EventuallyEq.rfl⟩

theorem PageSobolev.unique_trace (h : PageSobolev F D₀) :
    ∃! z : Boundary.Z d, HasTrace F D₀ z := by
  obtain ⟨z,e⟩ := h.trace
  exact ⟨z,e,fun y r => Lp.ext (r.unique e)⟩


theorem PageSobolev.grad_unique {P : Flat d → Flat d}
    (h : PageSobolev F D₀) (m : PageSobolev F P) : D₀ =ᵐ[half d] P := by
  have b : ∀ᵐ x ∂half d, x ∈ upper d → (D₀-P) x = 0 := by
    apply detect (upper_open d) (h.2.1.sub m.2.1)
    intro v φ c k s
    have a : MemLp φ 2 (half d) := c.continuous.memLp_of_hasCompactSupport k
    simp only [Pi.sub_apply,inner_sub_left,mul_sub]
    rw [integral_sub (show Integrable (fun x => φ x * inner ℝ (D₀ x) v) (half d)
        from a.integrable_mul (h.2.1.inner_const (𝕜 := ℝ) v))
      (show Integrable (fun x => φ x * inner ℝ (P x) v) (half d)
        from a.integrable_mul (m.2.1.inner_const (𝕜 := ℝ) v)),h.2.2 _ c k s,m.2.2 _ c k s,
      sub_self]
  filter_upwards [b,ae_restrict_mem (upper_open d).measurableSet] with x e i
  exact sub_eq_zero.mp (e i)

def PageSobolev.boundary (h : PageSobolev F D₀) : Boundary.Z d := h.trace.choose

theorem PageSobolev.boundary_spec (h : PageSobolev F D₀) : HasTrace F D₀ h.boundary :=
  h.trace.choose_spec

theorem PageSobolev.boundary_bound (h : PageSobolev F D₀) :
    ‖h.boundary‖^2 ≤ (∫ x, ‖F x‖^2 ∂half d) + ∫ x, ‖D₀ x‖^2 ∂half d := by
  have r := h.boundary_spec.congr h.1.coeFn_toLp h.2.1.coeFn_toLp EventuallyEq.rfl
  obtain ⟨A,B,C,m,x,y,t⟩ := Boundary.smooth_dense (a := h.1.toLp _) (p := h.2.1.toLp _)
    (z := h.boundary) r
  rw [← norm_sq_ae h.1.coeFn_toLp,← norm_sq_ae h.2.1.coeFn_toLp]
  exact le_of_tendsto_of_tendsto' (t.norm.pow 2) ((x.norm.pow 2).add (y.norm.pow 2))
    (fun n => (m n).bound)


theorem pagewise_iff [NeZero N] :
    (∃ w : Space N d, ⇑((form N d).j w) =ᵐ[μ N d] f ∧ ⇑(slopeL N d w) =ᵐ[μ N d] G) ↔
      ∃ h : ∀ i : Fin N, PageSobolev (f ∘ fold i) (G ∘ fold i),
        ∀ i j, (h i).boundary = (h j).boundary := by
  rw [← matching_iff]
  constructor
  · intro m
    refine ⟨m.sobolev,fun i j => Lp.ext ?_⟩
    exact ((m.sobolev i).boundary_spec.unique (m.choose_spec i)).trans
      ((m.choose_spec j).unique (m.sobolev j).boundary_spec)
  rintro ⟨h,e⟩
  refine ⟨(h 0).boundary,fun i => ?_⟩
  rw [e 0 i]
  exact (h i).boundary_spec

end
end LiYau.Book
