import LiYau.FormStationary
import LiYau.FormWeakLocalLY

/-! # The Cheng–Yau estimate for arbitrary representatives of positive weakly harmonic functions -/
open Set Filter Topology MeasureTheory Real Metric
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} (h : D.IsDirichlet)
variable [LocallyCompactSpace X] [SecondCountableTopology X] [BorelSpace X]
  [μ.Regular] [SigmaFinite μ] (d : h.EnergyDominant)
variable {M N R C A δ c : ℝ} {p : ℝ → X → X → ℝ}
variable (m : h.Intrinsic d) [CompleteSpace X] [μ.IsOpenPosMeasure]
variable {S : Set ℝ}

def HasCY (R C : ℝ) : Prop :=
  ∀ (z : X) (r : ℝ), 0 < r → r ≤ R → ∀ u : X → ℝ,
    D.WeakPoisson (ball z (2*r)) u (fun _ => 0) →
    (∀ᵐ y ∂μ, y ∈ ball z (2*r) → 0 < u y) →
    ∀ᵐ y ∂μ.restrict (ball z r), √(h.localGamma d (fun x => log (u x)) y) ≤ C/r

namespace Kernel
variable (K : h.Kernel p)
include K m
variable (hc : 1 ≤ c)
    (Dbl : ∀ (x : X) (r : ℝ), 0 < r → r ≤ R →
      μ (ball x (2*r)) ≤ ENNReal.ofReal c * μ (ball x r))
    (hC : 0 ≤ C) (W : h.HasWBE d p R C) (hR : 0 < R)
include hc Dbl hC W hR
open ShortTimeKernel

theorem wbe_cheng_yau : h.HasCY d R (2*√(reverseCost hc hC)) := by
  let : ProperSpace X := h.intrinsic_proper d m
  intro z r hr j u e n
  apply patch_ae
  intro o ho
  have i : closure (ball o r) ⊆ ball z (2*r) := by
    intro x hx
    rw [mem_ball] at ho ⊢
    linarith [mem_closedBall.mp (closure_ball_subset_closedBall hx),dist_triangle x o z]
  obtain ⟨a,E,L⟩ := e.harmonic_patch isOpen_ball (nonempty_ball.mpr hr)
    ((isCompact_closedBall _ _).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall) i
  have d₀ := (ae_restrict_iff' measurableSet_ball).mp E
  obtain ⟨v,hv,cv,pp⟩ := stationary_positive h (K.wbe_weak_phi h d m hc Dbl hC W hR)
    hR (lt_of_lt_of_le one_pos (le_max_left _ _)) isOpen_ball L (by
      filter_upwards [n,d₀] with x hx hx' hxo
      rw [hx' hxo]
      exact hx (i (subset_closure hxo)))
  have S := stationary_classical hv cv L
  have k : closedBall o (r/2) ⊆ ball o r := closedBall_subset_ball (by linarith)
  have f : D.LocalSol (cyl 0 o (r/2)) (fun _ => v) (fun _ _ => 0) :=
    ⟨univ,ball o r,isOpen_univ,isOpen_ball,fun _ hx => ⟨trivial,k hx.2⟩,S⟩
  have A := K.wbe_local_LY h d m hc Dbl hC W hR (by positivity) (by linarith) f
    (fun q hq => pp _ (k hq.2)) (s:=0) (by nlinarith) le_rfl
  have H := h.localGamma_local d (f:=fun y => log (u y)) (g:=fun y => log (v y))
    (c:=0) (isOpen_ball (x:=o) (ε:=r)) (by
      filter_upwards [d₀,(ae_restrict_iff' measurableSet_ball).mp hv] with y hy hy' hy₀
      rw [← hy hy₀,← hy' hy₀,add_zero])
  refine ⟨ball o (r/2/4),isOpen_ball,mem_ball_self (by positivity),?_⟩
  filter_upwards [A,ae_restrict_of_ae_restrict_of_subset
    (ball_subset_ball (by linarith : r/2/4 ≤ r)) H] with y hy he
  rw [he]
  simp only [zero_div,mul_zero,sub_zero] at hy
  refine (sqrt_le_sqrt hy).trans_eq ?_
  rw [sqrt_div' _ (sq_nonneg _),sqrt_sq (by positivity)]
  ring

end Kernel
end
end LiYau.FormData.IsDirichlet
