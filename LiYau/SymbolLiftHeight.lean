import LiYau.SymbolLiftBand
import LiYau.SymbolStairs

/-! # Proper functions with bounded first-order lift cost -/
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

variable {A} {Z : DiffusionSymbol I X} {r B C : ℝ}


open LiYau.Interval

theorem LiftCost.mono (h : A.LiftCost Z f x 1 B) (l : B ≤ C) :
    A.LiftCost Z f x 1 C :=
  h.rescale (r:=1) (by rw [one_smul]) (by simpa)

def LiftHeight (A Z : DiffusionSymbol I X) : Prop :=
  ∃ (f : X → ℝ) (B : ℝ), CMDiff ∞ f ∧ (∀ r : ℝ, IsCompact {x | f x ≤ r}) ∧
    Dense {x | A.LiftCost Z f x 1 B}

theorem LiftHeight.tests (h : A.LiftHeight Z) : A.LiftTests Z := by
  obtain ⟨f,B,c,k,t⟩ := h
  obtain ⟨b,_,j,_⟩ := transition_bounds
  intro D d ε p
  obtain ⟨M,m⟩ := d.exists_bound_of_continuousOn c.continuous.continuousOn
  let η := ε/(b^2+1)
  have P : 0 < η := by unfold η; positivity
  let W := |B|/η+1
  have w : 0 < W := by unfold W; positivity
  have G : B ≤ η*W^2 := by
    have H : 1 ≤ W := by unfold W; exact le_add_of_nonneg_left (by positivity)
    apply le_trans _ (mul_le_mul_of_nonneg_left (show W ≤ W^2 by nlinarith) P.le)
    unfold W
    rw [mul_add,mul_div_cancel₀ _ P.ne']
    linarith [le_abs_self B]
  obtain ⟨g,u,l,q,_,e,v⟩ := lift_band (A:=A) (Z:=Z) w P c (k (M+W)) j
    (fun x _ => closure_mono (fun _ hx => LiftCost.mono hx G) (t x))
  refine ⟨g,u,l,fun x => pow_le_one₀ (q x).1 (q x).2,fun x hx => e x ((le_abs_self _).trans (m x hx)),v.mono ?_⟩
  intro x hx
  apply LiftCost.mono hx
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) P.le).trans
    (div_mul_cancel₀ _ (by positivity)).le

/-- A locally finite sum. Each neighborhood sees only a single active
layer, so the dense sets for the individual lifts need not intersect. -/
theorem Shells.liftHeight {u : ℕ → X → ℝ} {a : ℕ → ℝ} (h : Shells u a)
    (j : ∀ n, CMDiff ∞ (u n)) (b : ∀ n, Dense {x | A.LiftCost Z (u n) x 1 B}) :
    A.LiftHeight Z := by
  have c := h.smooth j
  refine ⟨stairs u a,B,c,h.proper c.continuous,?_⟩
  intro x
  obtain ⟨n,q,e⟩ := h.local_step x
  apply _root_.mem_closure_iff.mpr
  intro U o i
  obtain ⟨V,l,v,m⟩ := _root_.mem_nhds_iff.mp e
  obtain ⟨y,⟨hy,vy⟩,p⟩ := _root_.mem_closure_iff.mp (b n x) (U ∩ V)
    (o.inter v) ⟨i,m⟩
  have E : stairs u a =ᶠ[𝓝 y] fun z => ((-1:ℝ) • u n) z + q :=
    mem_of_superset (v.mem_nhds vy) l
  have H : CMDiff ∞ ((-1:ℝ) • u n) := contMDiff_const.mul (j n)
  refine ⟨y,hy,LiftCost.rescale p (r:=-1) ?_ (by simp)⟩
  have F : mvfderiv I (stairs u a) y =
      mvfderiv I (((-1:ℝ) • u n) + fun _ => q) y := by
    unfold mvfderiv
    rw [E.mfderiv_eq]
    rfl
  rw [F,mvfderiv_add ((H y).mdifferentiableAt (by simp)) mdifferentiableAt_const,
    mvfderiv_const,add_zero,scaled_differential (j n)]
end DiffusionSymbol
end
end LiYau
