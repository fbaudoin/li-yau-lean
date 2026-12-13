import LiYau.SymbolOpJoint

/-! # Lifting smooth compact paths into the symbol form via the unit resolvent -/
open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau
noncomputable section
open VectorForm
variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
set_option backward.isDefEq.respectTransparency false
namespace DiffusionSymbol
variable {f g : X → ℝ} {x : X} (A : DiffusionSymbol I X)
variable [MeasurableSpace X] {μ : Measure X}
variable {A} [BorelSpace X] [IsLocallyFiniteMeasure μ]
  [FiniteDimensional ℝ E] [LocallyCompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace E] [BorelSpace E] {ν : Measure E} [ν.IsAddHaarMeasure]
  (s : SmoothDensity I μ ν)
include s
variable [I.Boundaryless] {u : ℝ → X → ℝ} {K O : Set X} {J L : Set ℝ}
local notation "P" => ModelWithCorners.prod 𝓘(ℝ,ℝ) I
local notation "S" => 𝓘(ℝ,ℝ)
open Curvature

theorem form_path (A : DiffusionSymbol I X)
    (c : ContMDiff P S ∞ u.uncurry) (k : IsCompact K)
    (z : ∀ t, ∀ y ∉ K, u t y = 0) :
    ∃ a : ℝ → A.Space μ, ContDiff ℝ ∞ a ∧ ∀ t, ⇑((A.form μ).j (a t)) =ᵐ[μ] u t := by
  have b (t : ℝ) (x : X) : Joint I u t x := Eventually.of_forall c
  have h (t) : CMDiff ∞ (u t) := fun y => (b t y).space
  have m (t) : HasCompactSupport (u t) :=
    HasCompactSupport.of_support_subset_isCompact k (fun y hy => by_contra fun j => hy (z t y j))
  choose a v e r p using fun t => A.generator s (h t) (m t)
  let g := fun t => (A.form μ).j (a t)
  have l : ContDiff ℝ ∞ g := contDiffOn_univ.mp
    (compact_L2_smooth (I:=I) (f:=u) isOpen_univ k (fun _ _ _ => c _) (fun t _ => z t)
      (fun t _ => e t))
  have d : ContDiff ℝ ∞ v := contDiffOn_univ.mp
    (compact_L2_smooth (I:=I) (f:=fun t => A.operator s (u t)) isOpen_univ k
      (fun _ _ _ => A.op_joint s c _) (fun t _ => A.op_vanish s (h t) k (z t))
      (fun t _ => r t))
  let H := A.dirichlet s
  refine ⟨_,H.unitLift.contDiff.comp (l.sub d),fun t => ?_⟩
  change ⇑((A.form μ).j (H.unitLift (g t - v t))) =ᵐ[μ] u t
  rw [H.unitLift_eq,sub_eq_add_neg,(H.operator_iff_resolvent _ _).mp (p t)]
  exact e t

omit s [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] in
theorem form_path_deriv {a : ℝ → A.Space μ}
    (c : ContMDiff P S ∞ u.uncurry) (k : IsCompact K)
    (z : ∀ s, ∀ y ∉ K, u s y = 0) (l : ContDiff ℝ ∞ a)
    (e : ∀ s, ⇑((A.form μ).j (a s)) =ᵐ[μ] u s) (t : ℝ) :
    ⇑((A.form μ).j (deriv a t)) =ᵐ[μ] dt u t := by
  have b (s : ℝ) (x : X) : Joint I u s x := Eventually.of_forall c
  have h : CMDiff ∞ (dt u t) := fun y => (b t y).dt.space
  have g (y : X) (hy : y ∉ K) : dt u t y = 0 :=
    (b t y).time.unique ((hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall fun s => z s y hy))
  have p := h.continuous.memLp_of_hasCompactSupport (μ:=μ) (p:=2)
    (HasCompactSupport.of_support_subset_isCompact k (fun y hy => by_contra fun j => hy (g y j)))
  have d := compact_L2_deriv (f:=u) (g:=dt u) (v:=fun s => (A.form μ).j (a s))
    isOpen_univ (mem_univ t) k (fun y _ => (b t y).dt.self_of_nhds.continuousAt)
    (fun s _ y _ => (b s y).time) (fun s _ => z s) g (fun s _ => e s) p.coeFn_toLp
  have r := (A.form μ).j.hasFDerivAt.comp_hasDerivAt t
    (l.differentiable (by simp) t).hasDerivAt
  rw [r.unique d]
  exact p.coeFn_toLp


end DiffusionSymbol
end
end LiYau
