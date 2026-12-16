import LiYau.MathlibAll
import LiYau.Form.Core

/-! # The horizontal Sobolev graph as a closed subspace of a finite L² sum -/
open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau
noncomputable section
variable {E H X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
namespace VectorForm
abbrev Field (I : ModelWithCorners ℝ E H) (X : Type*) [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X] :=
  {v : (x : X) → TangentSpace I x //
    ContMDiff I I.tangent ∞ (fun x : X => (v x : TangentBundle I X))}

variable {v : Field I X} [Fintype ι] {V : ι → Field I X}
  {f g : X → ℝ} {x : X}

def horizontal (v : Field I X) (f : X → ℝ) (x : X) : ℝ :=
  mvfderiv I f x (v.val x)

def horizontalPair (V : ι → Field I X) (f g : X → ℝ) (x : X) : ℝ :=
  ∑ i, horizontal (V i) f x * horizontal (V i) g x

def horizontalNorm (V : ι → Field I X) (f : X → ℝ) (x : X) : ℝ :=
  √(horizontalPair V f f x)

theorem horizontal_mul (v : Field I X) (a : CMDiff ∞ f) (b : CMDiff ∞ g) (x : X) :
    horizontal v (f*g) x = f x * horizontal v g x + g x * horizontal v f x := by
  unfold horizontal
  rw [mvfderiv_mul ((a x).mdifferentiableAt (by simp)) ((b x).mdifferentiableAt (by simp))]
  rfl

theorem horizontal_continuous (v : Field I X) (a : CMDiff ∞ f) :
    Continuous (horizontal v f) := by
  exact (a.mvfderiv v.property (by simp)).continuous

theorem horizontalPair_continuous (V : ι → Field I X)
    (a : CMDiff ∞ f) (b : CMDiff ∞ g) : Continuous (horizontalPair V f g) :=
  continuous_finsetSum _ fun i _ => (horizontal_continuous (V i) a).mul (horizontal_continuous (V i) b)

theorem horizontalNorm_continuous (V : ι → Field I X) (a : CMDiff ∞ f) :
    Continuous (horizontalNorm V f) := (horizontalPair_continuous V a a).sqrt

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X}

omit [MeasurableSpace X] [BorelSpace X] in
theorem horizontal_congr (v : Field I X) (e : f =ᶠ[𝓝 x] g) :
    horizontal v f x = horizontal v g x := by
  unfold horizontal mvfderiv
  rw [e.mfderiv_eq]
  rfl

omit [MeasurableSpace X] [BorelSpace X] in
theorem off (v : Field I X) (j : x ∉ tsupport f) : horizontal v f x = 0 := by
  rw [horizontal_congr v (notMem_tsupport_iff_eventuallyEq.mp j)]
  simp [horizontal,mvfderiv_zero]

abbrev Ambient (μ : Measure X) (ι : Type*) [Fintype ι] :=
  PiLp 2 (fun _ : Option ι => Lp ℝ 2 μ)

def component (V : ι → Field I X) (f : X → ℝ) : Option ι → X → ℝ
  | none => f
  | some i => horizontal (V i) f

omit [BorelSpace X] [MeasurableSpace X] [Fintype ι] in
theorem component_add (V : ι → Field I X) (c : CMDiff ∞ f) (d : CMDiff ∞ g)
    (j : Option ι) (x : X) :
    component V (f+g) j x = component V f j x + component V g j x := by
  cases j with
  | none => rfl
  | some i =>
    simp only [component,horizontal,mvfderiv_add ((c x).mdifferentiableAt (by simp))
      ((d x).mdifferentiableAt (by simp))]
    rfl

omit [BorelSpace X] [MeasurableSpace X] [Fintype ι] in
theorem component_smul (V : ι → Field I X) (c : CMDiff ∞ f) (r : ℝ)
    (j : Option ι) (x : X) :
    component V (r • f) j x = r * component V f j x := by
  cases j with
  | none => rfl
  | some i =>
    change horizontal (V i) ((fun _ => r) * f) x = _
    rw [horizontal_mul _ contMDiff_const c]
    simp [horizontal,component,mvfderiv_const]

def core (μ : Measure X) (V : ι → Field I X) : Submodule ℝ (Ambient μ ι) where
  carrier := {a | ∃ f : X → ℝ, CMDiff ∞ f ∧ HasCompactSupport f ∧
    ∀ j, ⇑(a j) =ᵐ[μ] component V f j}
  zero_mem' := by
    refine ⟨0,contMDiff_const,HasCompactSupport.zero,?_⟩
    intro j
    apply (Lp.coeFn_zero ℝ 2 μ).trans
    filter_upwards with x
    cases j <;> simp [component,horizontal,mvfderiv_zero]
  add_mem' := by
    rintro a b ⟨u,c,k,e⟩ ⟨v,d,l,q⟩
    refine ⟨u+v,c.add d,k.add l,fun j => ?_⟩
    change ⇑(a j + b j) =ᵐ[μ] _
    filter_upwards [Lp.coeFn_add (a j) (b j),e j,q j] with x hx hy hz
    rw [hx,Pi.add_apply,hy,hz,component_add V c d]
  smul_mem' := by
    rintro r a ⟨u,c,k,e⟩
    refine ⟨r • u,contMDiff_const.mul c,k.smul_left,fun j => ?_⟩
    change ⇑(r • a j) =ᵐ[μ] _
    filter_upwards [Lp.coeFn_smul r (a j),e j] with x hx hy
    rw [hx,Pi.smul_apply,smul_eq_mul,hy,component_smul V c]

abbrev graph (μ : Measure X) (V : ι → Field I X) :=
  (core μ V).topologicalClosure

abbrev Space (μ : Measure X) (V : ι → Field I X) := ↥(graph μ V)

instance (μ : Measure X) (V : ι → Field I X) : CompleteSpace (Space μ V) :=
  (core μ V).isClosed_topologicalClosure.completeSpace_coe

def read (μ : Measure X) (V : ι → Field I X) (j : Option ι) :
    Space μ V →L[ℝ] Lp ℝ 2 μ :=
  (PiLp.proj 2 (fun _ : Option ι => Lp ℝ 2 μ) j).comp (graph μ V).subtypeL

end VectorForm
end
end LiYau
