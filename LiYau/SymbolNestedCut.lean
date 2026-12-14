import LiYau.SymbolCutoffAnalytic

/-! # Reducing uniform derivative bounds by averaging nested cutoffs -/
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
variable {A} [BorelSpace X]
  [FiniteDimensional ℝ E] [LocallyCompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace E] [BorelSpace E] {ν : Measure E} [ν.IsAddHaarMeasure]
  (s : SmoothDensity I μ ν)

open Curvature
variable [I.Boundaryless]

def Bumps (A : DiffusionSymbol I X) (s : SmoothDensity I μ ν) (B : ℝ) :=
  ∀ D : Set X, IsCompact D → ∃ g : X → ℝ, CMDiff ∞ g ∧ HasCompactSupport g ∧
    (∀ x ∈ D, g x = 1) ∧ ∀ x, 0 ≤ g x ∧ g x ≤ 1 ∧
      A.operator s g x ≤ B ∧ A.pair g g x ≤ B

variable {B : ℝ}
include s
private theorem half_at (h : CMDiff ∞ f) (j : A.operator s f x ≤ B)
    (k : A.pair f f x ≤ B) {r : ℝ} (e : g =ᶠ[𝓝 x] fun y => (1/2:ℝ)*f y + r)
    (d : CMDiff ∞ g) :
    A.operator s g x ≤ B/2 ∧ A.pair g g x ≤ B/2 := by
  have P : CMDiff ∞ ((1/2:ℝ) • f) := contMDiff_const.mul h
  have E : g =ᶠ[𝓝 x] fun y => ((1/2:ℝ) • f) y + r := e
  erw [A.op_congr s d (P.add contMDiff_const) E,A.pair_congr E,
    A.op_translate s P,A.shift_energy P,A.op_scale s _ h,Pi.smul_apply,smul_eq_mul,
    A.pair_scale P h,A.pair_comm _ f,A.pair_scale h h]
  constructor <;> linarith [A.pair_nonneg f x]

theorem Bumps.half (b : A.Bumps s B) : A.Bumps s (B/2) := by
  intro D h
  obtain ⟨f,c,k,w,v⟩ := b D h
  obtain ⟨U,l,o⟩ := exists_compact_superset (h.union k.isCompact)
  obtain ⟨g,d,m,a,z⟩ := b U l
  let F := (1/2:ℝ) • (f+g)
  have J : CMDiff ∞ F := contMDiff_const.mul (c.add d)
  refine ⟨F,J,(k.add m).smul_left,?_,?_⟩
  · intro x hx
    have := a x (interior_subset (o (Or.inl hx)))
    simp [F,this,w x hx]
    norm_num
  intro x
  obtain ⟨p,q,r,t⟩ := v x
  obtain ⟨p',q',r',t'⟩ := z x
  refine ⟨?_,?_,?_⟩
  · change 0 ≤ (1/2:ℝ)*(f x + g x)
    positivity
  · change (1/2:ℝ)*(f x + g x) ≤ 1
    linarith
  by_cases L : x ∈ tsupport f
  · apply half_at s c r t (r:=1/2) _ J
    filter_upwards [mem_interior_iff_mem_nhds.mp (o (Or.inr L))] with y hy
    simp only [F,Pi.smul_apply,Pi.add_apply,smul_eq_mul,a y hy]
    ring
  apply half_at s d r' t' (r:=0) _ J
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp L] with y hy
  simp [F,hy]

theorem Bumps.cutoffs (b : A.Bumps s B) : A.LaplaceCutoffs s := by
  intro D k ε i
  have J (n : ℕ) : A.Bumps s (B/2^n) := by
    induction n with
    | zero => simpa
    | succ n ih => rw [pow_succ,← div_div]; exact ih.half s
  have L : Tendsto (fun n : ℕ => B/2^n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  obtain ⟨n,h⟩ := (L.eventually (gt_mem_nhds (lt_min (by norm_num : (0:ℝ)<1/16) (half_pos (half_pos i))))).exists
  obtain ⟨f,c,l,w,v⟩ := J n D k
  refine ⟨f*f,⟨c.mul c,l.mul_right,?_⟩,fun x hx => by simp [w x hx],?_⟩
  all_goals
    intro x
    obtain ⟨p,q,r,t⟩ := v x
    have m : A.operator s (f*f) x ≤ min (1/16) (ε/2/2)*4 := by
      rw [A.op_product s c c]
      have R := r.trans h.le
      have W := mul_le_mul_of_nonneg_left R p
      have Z := mul_le_of_le_one_left (show 0 ≤ min (1/16) (ε/2/2) by positivity) q
      linarith
  · have P := m.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by norm_num))
    have Q : A.pair (f*f) (f*f) x = 4*(f x*f x)*A.pair f f x := by
      rw [A.product_energy c c]
      simp only [Pi.mul_apply,Pi.add_apply]
      ring
    rw [A.op_product s (c.mul c) (c.mul c),Q,Pi.mul_apply]
    have U := mul_self_nonneg (f x)
    refine ⟨U,(mul_le_of_le_one_right p q).trans q,by linarith,?_⟩
    linarith only [mul_le_mul_of_nonneg_left P U,
      mul_le_mul_of_nonneg_left (t.trans (h.le.trans (min_le_left _ _))) U]
  exact m.trans (by linarith [min_le_right (1/16:ℝ) (ε/2/2)])
end DiffusionSymbol
end
end LiYau
