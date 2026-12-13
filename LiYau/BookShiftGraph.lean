import LiYau.BookShiftDerivative

/-! # Translation invariance and differences in the Euclidean Sobolev graph -/
open Set Filter Topology MeasureTheory Metric Real
open scoped ENNReal NNReal ContDiff
namespace LiYau.Book.Sobolev
noncomputable section
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}

local notation "ν" => (volume : Measure E)
variable {u : Lp ℝ 2 (volume : Measure E)} {G : Lp E 2 (volume : Measure E)}

omit [MeasurableSpace E] [BorelSpace E] in
theorem shifted_gradient {φ : E → ℝ} (p : ContDiff ℝ ∞ φ) (v x : E) :
    gradient (fun y => φ (y+v)) x = gradient φ (x+v) := by
  have e := (p.differentiable (by simp) (x+v)).hasFDerivAt.comp x
    ((hasFDerivAt_id (𝕜 := ℝ) x).add_const v)
  unfold gradient
  rw [show fderiv ℝ (fun y => φ (y+v)) x = fderiv ℝ φ (x+v) from e.fderiv]

theorem test_shift (h : (u,G) ∈ TestPairs E) (v : E) :
    (shift v u,shift v G) ∈ TestPairs E := by
  obtain ⟨φ,c,k,(a : ⇑u =ᵐ[ν] φ),(b : ⇑G =ᵐ[ν] gradient φ)⟩ := h
  refine ⟨fun x => φ (x+v),c.comp (contDiff_id.add contDiff_const),
    k.comp_homeomorph (Homeomorph.addRight v),shift_ae (u := u) (f := φ) v a,?_⟩
  apply (shift_ae (u := G) (f := gradient φ) v b).trans
  exact Eventually.of_forall fun x => (shifted_gradient c v x).symm

theorem test_difference (h : (u,G) ∈ TestPairs E) (v : E) :
    (shift v u - u,shift v G - G) ∈ TestPairs E := by
  obtain ⟨φ,c,k,(a : ⇑u =ᵐ[ν] φ),(b : ⇑G =ᵐ[ν] gradient φ)⟩ := h
  obtain ⟨ψ,p,q,(r : ⇑(shift v u) =ᵐ[ν] ψ),(s : ⇑(shift v G) =ᵐ[ν] gradient ψ)⟩ :=
    test_shift (u := u) (G := G) ⟨φ,c,k,a,b⟩ v
  refine ⟨ψ-φ,p.sub c,q.sub k,(Lp.coeFn_sub _ _).trans (r.sub a),
    (Lp.coeFn_sub _ _).trans ((s.sub b).trans ?_)⟩
  filter_upwards with x
  rw [Pi.sub_apply,gradient,gradient,gradient,fderiv_sub (p.differentiable (by simp) x)
    (c.differentiable (by simp) x),map_sub]

theorem graph_difference (h : (u,G) ∈ closure (TestPairs E)) (v : E) :
    (shift v u - u,shift v G - G) ∈ closure (TestPairs E) := by
  obtain ⟨p,m,l⟩ := mem_closure_iff_seq_limit.mp h
  have x := l.fst_nhds
  have y := l.snd_nhds
  exact mem_closure_of_tendsto
    (((((shift v).continuous.tendsto u).comp x).sub x).prodMk_nhds
      ((((shift v).continuous.tendsto G).comp y).sub y))
    (Eventually.of_forall fun n => test_difference (u := (p n).1) (G := (p n).2) (m n) v)


def EnergyEquation (G : Lp E 2 (volume : Measure E)) (g : Lp ℝ 2 (volume : Measure E)) :=
  ∀ (x : Lp ℝ 2 ν) (y : Lp E 2 ν), (x,y) ∈ TestPairs E → inner ℝ G y = inner ℝ g x

variable {g : Lp ℝ 2 (volume : Measure E)}

theorem EnergyEquation.extend (q : EnergyEquation G g)
    {x : Lp ℝ 2 ν} {y : Lp E 2 ν} (p : (x,y) ∈ closure (TestPairs E)) :
    inner ℝ G y = inner ℝ g x := by
  obtain ⟨w,m,t⟩ := mem_closure_iff_seq_limit.mp p
  exact tendsto_nhds_unique_of_eventuallyEq (tendsto_const_nhds.inner t.snd_nhds)
    (tendsto_const_nhds.inner t.fst_nhds) (Eventually.of_forall fun n => q _ _ (m n))

theorem EnergyEquation.bound (q : EnergyEquation G g)
    (h : (u,G) ∈ closure (TestPairs E)) (v : E) :
    ‖shift v G - G‖ ≤ ‖g‖ * ‖v‖ := by
  have b := graph_difference h v
  have k := shift_bound b (-v)
  rw [norm_neg] at k
  have e := q.extend (graph_difference b (-v))
  rw [inner_sub_right,← shift_inner,← inner_sub_left,real_inner_self_eq_norm_sq] at e
  have p := le_trans e.le (((le_abs_self _).trans (abs_real_inner_le_norm _ _)).trans
    (mul_le_mul_of_nonneg_left k (norm_nonneg _)))
  rw [← mul_assoc,pow_two] at p
  rcases (norm_nonneg (shift v G - G)).eq_or_lt with r|r
  · rw [← r]; positivity
  exact le_of_mul_le_mul_right p r

end
end LiYau.Book.Sobolev
