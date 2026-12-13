import LiYau.BookViewLift

/-! # Reconstructing a form element from matching weak traces -/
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

theorem Matching.page (h : Matching f G) (i j : Fin N) :
    ∃ w : Space N d, ∀ k,
      pull k (value N d w) = (h.sobolev (if k = i then i else j)).1.toLp _ ∧
      pull k (slopeL N d w) = (h.sobolev (if k = i then i else j)).2.1.toLp _ := by
  obtain ⟨u,P,a,b,l,m,n,r,s⟩ := (h.choose_spec i).join (h.choose_spec j)
  obtain ⟨w,e⟩ := view_domain i a b l
  refine ⟨w,fun k => ?_⟩
  rw [(e k).1,(e k).2]
  by_cases q : k = i
  · simp only [q,ite_true]
    exact ⟨Lp.ext (((topHalf_ae a.coeFn_toLp).trans m).trans
      (h.sobolev i).1.coeFn_toLp.symm),Lp.ext (((topHalf_ae b.coeFn_toLp).trans n).trans
      (h.sobolev i).2.1.coeFn_toLp.symm)⟩
  simp only [q,ite_false]
  refine ⟨Lp.ext (((botHalf_ae a.coeFn_toLp).trans r).trans
    (h.sobolev j).1.coeFn_toLp.symm),Lp.ext ?_⟩
  apply (botGrad_ae b.coeFn_toLp).trans
  refine EventuallyEq.trans ?_ (h.sobolev j).2.1.coeFn_toLp.symm
  filter_upwards [s] with x t
  rw [Function.comp_apply,t,Function.comp_apply,mirror_mirror]

private theorem recover {E W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (p : Fin N → E) (j : Fin N) (P : Fin N → W →L[ℝ] E) (w : Fin N → W)
    (e : ∀ i k, P k (w i) = p (if k = i then i else j)) (k : Fin N) :
    P k (w j + ∑ i, (w i - w j)) = p k := by
  rw [map_add,map_sum,Finset.sum_eq_single k]
  · simp [e]
  · intro i _ n
    simp [e,Ne.symm n]
  simp

theorem Matching.domain [NeZero N] (h : Matching f G) :
    ∃ w : Space N d, ⇑(value N d w) =ᵐ[μ N d] f ∧ ⇑(slopeL N d w) =ᵐ[μ N d] G := by
  choose w e using fun i => h.page i 0
  refine ⟨w 0 + ∑ i, (w i - w 0),pages_ae.mpr fun k => ?_,pages_ae.mpr fun k => ?_⟩
  · have l := recover (fun i => (h.sobolev i).1.toLp _) 0
      (fun i => (pull i).comp (value N d)) w (fun i k => (e i k).1) k
    exact (pull_ae k _).symm.trans ((EventuallyEq.of_eq (congrArg (fun z : Lp ℝ 2 (half d) => ⇑z) l)).trans
      (h.sobolev k).1.coeFn_toLp)
  have l := recover (fun i => (h.sobolev i).2.1.toLp _) 0
    (fun i => (pull i).comp (slopeL N d)) w (fun i k => (e i k).2) k
  exact (pull_ae k _).symm.trans ((EventuallyEq.of_eq (congrArg (fun z : Lp (Flat d) 2 (half d) => ⇑z) l)).trans
    (h.sobolev k).2.1.coeFn_toLp)

end
end LiYau.Book
