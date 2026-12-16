import LiYau.Vector.LiftRank

/-! # Horizontal curves in the product and their projections -/
open Set Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
namespace LiYau.VectorForm
noncomputable section
variable {E F ι β : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  {V : ι → Field 𝓘(ℝ,E) E} {D : β → F}
local notation "J" => 𝓘(ℝ,E)
local notation "P" => 𝓘(ℝ,E × F)
set_option backward.isDefEq.respectTransparency false
variable [Fintype ι] [Fintype β]
omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

theorem velocity_vector {γ : ℝ → E} {t : ℝ} {a : ι → ℝ} :
    Velocity V γ t a ↔ HasDerivAt γ (∑ i, a i • (show E from (V i).val (γ t))) t := by
  constructor
  · intro h
    have d := (HasMFDerivAt.hasFDerivAt h).hasDerivAt
    convert d using 1 <;> try rfl
    change _ = (1:ℝ) • (∑ i, a i • (V i).val (γ t))
    rw [one_smul]
  exact fun h => h.hasFDerivAt.hasMFDerivAt

theorem velocity_product {γ : ℝ → E × F} {t : ℝ} {a : ι ⊕ β → ℝ} :
    Velocity (liftSystem V D) γ t a ↔
      HasDerivAt γ ((∑ i, a (.inl i) • (show E from (V i).val (γ t).1)),
        (∑ j, a (.inr j) • D j)) t := by
  rw [velocity_vector,Fintype.sum_sum_type]
  have e : (∑ i, a (.inl i) • (show E × F from (liftSystem V D (.inl i)).val (γ t))) =
      ((∑ i, a (.inl i) • (show E from (V i).val (γ t).1)),(0:F)) := by
    ext <;> simp [Prod.fst_sum,Prod.snd_sum,liftSystem]
  have g : (∑ j, a (.inr j) • (show E × F from (liftSystem V D (.inr j)).val (γ t))) =
      ((0:E),∑ j, a (.inr j) • D j) := by
    ext <;> simp [Prod.fst_sum,Prod.snd_sum,liftSystem]
  rw [e,g]
  simp

theorem Travel.project {x y : E × F} {r : ℝ} (h : Travel (liftSystem V D) x y r) :
    Travel V x.1 y.1 r := by
  induction h with
  | join _ _ i j => exact i.join j
  | @arc r γ p c v =>
    refine Travel.arc (γ:=fun t => (γ t).1) p c.fst ?_
    intro t i
    obtain ⟨a,l,d⟩ := v t i
    refine ⟨fun j => a (.inl j),?_,velocity_vector.mpr (velocity_product.mp d).fst⟩
    rw [Fintype.sum_sum_type] at l
    exact (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans l

theorem Travel.lift_first {x y : E} {r : ℝ} (h : Travel V x y r) (D : β → F) (z : F) :
    Travel (liftSystem V D) (x,z) (y,z) r := by
  induction h with
  | join _ _ i j => exact i.join j
  | @arc r γ p c v =>
    refine Travel.arc (γ:=fun t => (γ t,z)) p (c.prodMk continuousOn_const) ?_
    intro t i
    obtain ⟨a,l,d⟩ := v t i
    refine ⟨Sum.elim a (fun _ => 0),by simpa [Fintype.sum_sum_type] using l,velocity_product.mpr ?_⟩
    simpa using (velocity_vector.mp d).prodMk (hasDerivAt_const t z)

theorem Travel.lift_second {x y : F} {r : ℝ} (h : Travel (constantFrame D) x y r)
    (V : ι → Field J E) (z : E) : Travel (liftSystem V D) (z,x) (z,y) r := by
  induction h with
  | join _ _ i j => exact i.join j
  | @arc r γ p c v =>
    refine Travel.arc (γ:=fun t => (z,γ t)) p (continuousOn_const.prodMk c) ?_
    intro t i
    obtain ⟨a,l,d⟩ := v t i
    refine ⟨Sum.elim (fun _ => 0) a,by simpa [Fintype.sum_sum_type] using l,velocity_product.mpr ?_⟩
    simpa [constantFrame] using (hasDerivAt_const t z).prodMk (velocity_vector.mp d)

end
end LiYau.VectorForm
