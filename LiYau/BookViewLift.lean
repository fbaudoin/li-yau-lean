import LiYau.BookViewMap

/-! # Lifting smooth compact functions through a single page view -/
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

theorem view_compact (i : Fin N) (k : HasCompactSupport F) :
    HasCompactSupport (fun x : Point N d => F (view x i)) := by
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_iUnion fun j : Fin N => k.isCompact.image (pair_lip i j).continuous)
  intro x h
  exact mem_iUnion.mpr ⟨x.idx,view x i,subset_tsupport F h,pair_other x i⟩

theorem view_grad (i j : Fin N) (c : ContDiff ℝ ∞ F) (a : v ∈ upper d) :
    grad (fun x : Point N d => F (view x i)) (fold j v) =
      if j = i then gradient F v else mirror (gradient F (mirror v)) := by
  let g (x : Point N d) := F (view x i)
  have e : g ∘ fold j =ᶠ[𝓝 v] (if j = i then F else F ∘ mirror) := by
    filter_upwards [(upper_open d).mem_nhds a] with z h
    simp only [Function.comp_apply,g,view,fold_open j h,fold_mem j (show 0 < z.snd from h).le]
    split <;> rfl
  rw [grad_fold g j a,e.gradient_eq]
  split
  · rfl
  exact grad_reflected (c.differentiable (by simp) _)

theorem view_lift (i : Fin N) {a : Lp ℝ 2 τ} {b : Lp (Flat d) 2 τ}
    (h : (a,b) ∈ Sobolev.TestPairs (Flat d)) :
    ∃ w : Space N d, ∀ j, pull j (value N d w) = (if j = i then topHalf d a else botHalf d a) ∧
      pull j (slopeL N d w) = (if j = i then topHalf d b else botGrad d b) := by
  obtain ⟨F,c,k,e,r⟩ := h
  obtain ⟨K,l⟩ := c.lipschitzWith_of_hasCompactSupport k (by simp)
  have p : LipschitzWith 1 (fun x : Point N d => view x i) :=
    LipschitzWith.of_dist_le_mul fun x y => by simpa using view_le x y i
  obtain ⟨w,m,n⟩ := lip_mem (l.comp p) (view_compact i k)
  refine ⟨w,fun j => ⟨Lp.ext ?_,Lp.ext ?_⟩⟩
  · apply (pull_ae j _).trans
    filter_upwards [pages_ae.mp m j,ae_restrict_mem (upper_open d).measurableSet,
      topHalf_ae e,botHalf_ae e] with x u v s t
    change value N d w (fold j x) = _
    change value N d w (fold j x) = F (view (fold j x) i) at u
    rw [u,view,fold_open j v,fold_mem j (show 0 < x.snd from v).le]
    split
    · exact s.symm
    exact t.symm
  apply (pull_ae j _).trans
  filter_upwards [pages_ae.mp n j,ae_restrict_mem (upper_open d).measurableSet,
    topHalf_ae r,botGrad_ae r] with x u v s t
  change slopeL N d w (fold j x) = _
  rw [u]
  change grad (fun x => F (view x i)) (fold j x) = _
  rw [view_grad i j c v]
  split
  · exact s.symm
  exact t.symm


theorem view_domain (i : Fin N) (a : MemLp F 2 volume) (b : MemLp D₀ 2 volume)
    (h : Sobolev.WeakGradient F D₀) :
    ∃ w : Space N d, ∀ j,
      pull j (value N d w) = (if j = i then topHalf d (a.toLp _) else botHalf d (a.toLp _)) ∧
      pull j (slopeL N d w) = (if j = i then topHalf d (b.toLp _) else botGrad d (b.toLp _)) := by
  obtain ⟨p,m,t⟩ := mem_closure_iff_seq_limit.mp (h.approx a b)
  choose w e using fun n => view_lift i (a := (p n).1) (b := (p n).2) (m n)
  apply page_limit (a := w)
  · intro j
    simp_rw [fun n => (e n j).1]
    by_cases q : j = i
    · simp only [q,ite_true]
      exact ((topHalf d).continuous.tendsto _).comp t.fst_nhds
    simp only [q,ite_false]
    exact ((botHalf d).continuous.tendsto _).comp t.fst_nhds
  intro j
  simp_rw [fun n => (e n j).2]
  by_cases q : j = i
  · simp only [q,ite_true]
    exact ((topHalf d).continuous.tendsto _).comp t.snd_nhds
  simp only [q,ite_false]
  exact ((botGrad d).continuous.tendsto _).comp t.snd_nhds

end
end LiYau.Book
