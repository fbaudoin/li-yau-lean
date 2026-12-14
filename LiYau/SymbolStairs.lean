import LiYau.SymbolShells

/-! # Constructing one proper function with bounded horizontal derivatives -/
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
include s
variable [I.Boundaryless]

def HasHeight (A : DiffusionSymbol I X) (s : SmoothDensity I μ ν) : Prop :=
  ∃ (f : X → ℝ) (C : ℝ), 0 ≤ C ∧ CMDiff ∞ f ∧ (∀ r : ℝ, IsCompact {x | f x ≤ r}) ∧
    ∀ x, 1 ≤ f x ∧ -C ≤ A.operator s f x ∧ A.pair f f x ≤ C

omit [IsManifold I ∞ X] [I.Boundaryless] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [ν.IsAddHaarMeasure] s [MeasurableSpace X] [BorelSpace X]
  [LocallyCompactSpace X] [SecondCountableTopology X] in
theorem Shells.smooth {u : ℕ → X → ℝ} {a : ℕ → ℝ} (h : Shells u a)
    (j : ∀ n, CMDiff ∞ (u n)) : CMDiff ∞ (stairs u a) := by
  intro x
  obtain ⟨n,c,e⟩ := h.local_step x
  exact (((contMDiff_const.mul (j n)).add contMDiff_const) x).congr_of_eventuallyEq e

theorem Shells.height {u : ℕ → X → ℝ} {a : ℕ → ℝ} (h : Shells u a)
    (j : ∀ n, CMDiff ∞ (u n)) {B : ℝ}
    (b : ∀ n x, A.operator s (u n) x ≤ B ∧ A.pair (u n) (u n) x ≤ B) :
    A.HasHeight s := by
  have C := h.smooth j
  refine ⟨stairs u a,|B|,abs_nonneg _,C,h.proper C.continuous,fun x => ⟨h.one_le x,?_⟩⟩
  obtain ⟨n,c,e⟩ := h.local_step x
  have P : CMDiff ∞ ((-1:ℝ) • u n) := contMDiff_const.mul (j n)
  have E : stairs u a =ᶠ[𝓝 x] fun y => ((-1:ℝ) • u n) y + c := e
  erw [A.op_congr s C (P.add contMDiff_const) E,A.pair_congr E,
    A.op_translate s P,A.shift_energy P,A.op_scale s _ (j n),Pi.smul_apply,smul_eq_mul,
    A.pair_scale P (j n),A.pair_comm _ (u n),A.pair_scale (j n) (j n)]
  constructor <;> linarith [(b n x).1,(b n x).2,le_abs_self B]

theorem Bumps.height {B : ℝ} (h : A.Bumps s B) : A.HasHeight s := by
  let U := CompactExhaustion.choice X
  choose v c k e b using fun n => h (U n) (U.isCompact n)
  choose w W using fun n => U.exists_superset_of_isCompact (k n).isCompact
  let i : ℕ → ℕ := Nat.rec 0 fun _ m => max m (w m) + 1
  have L (n) : i (n+1) = max (i n) (w (i n)) + 1 := rfl
  have J : StrictMono i := strictMono_nat_of_lt_succ fun n => by rw [L]; omega
  have P : Shells (v ∘ i) (fun _ => 1) := by
    refine ⟨fun _ => one_pos,fun n => k _,fun n x => ⟨(b _ x).1,(b _ x).2.1⟩,?_,?_,?_⟩
    · intro m n hm x hx
      have l : w (i m) < i n := lt_of_lt_of_le (by rw [L m]; omega : w (i m) < i (m+1))
        (J.monotone hm)
      filter_upwards [mem_interior_iff_mem_nhds.mp (U.subset_interior l (W _ hx))] with y hy using e _ y hy
    · intro x
      obtain ⟨n,hn⟩ := U.exists_mem x
      exact ⟨n,subset_tsupport _ ((e _ x (U.subset (J.id_le n) hn)).trans_ne one_ne_zero)⟩
    intro r
    obtain ⟨n,hn⟩ := exists_nat_gt r
    exact ⟨n,by simpa⟩
  exact P.height s (fun n => c _) (B:=B) (fun n x => (b _ x).2.2)

theorem HasHeight.bumps (h : A.HasHeight s) : ∃ B, A.Bumps s B := by
  obtain ⟨f,C,p,c,k,w⟩ := h
  apply bumps_of_exhaustion s p c k
  intro x
  obtain ⟨i,l,g⟩ := w x
  exact ⟨zero_le_one.trans i,(neg_le_neg (le_mul_of_one_le_right p i)).trans l,
    g.trans (le_mul_of_one_le_right p (one_le_pow₀ i))⟩
end DiffusionSymbol
end
end LiYau
