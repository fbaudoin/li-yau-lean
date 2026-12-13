import LiYau.VaryingJetCriterion
import LiYau.VectorFreeProjection

/-! # Quadratic approximation on the free step-two model -/
open Set Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
namespace LiYau.Varying
open LiYau.VectorForm
noncomputable section
variable {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  {V : ι → VectorForm.Field 𝓘(ℝ,F) F}
  {U : ι → VectorForm.Field 𝓘(ℝ,E) E}
  {Y : F × ℝ → ι → VectorForm.Field 𝓘(ℝ,E × F) (E × F)}
  {Φ : F × ℝ → E × F → F} {x : F} {n : ℕ}
local notation "J" => 𝓘(ℝ,E × F)
local notation "P" => F × ℝ
local notation "D" => E × F
set_option backward.isDefEq.respectTransparency false

open VectorForm.FreeTwo
variable [Fintype ι] [LinearOrder ι]
local notation "X" => (FreeTwo.Axis ι → ℝ)

def quad (V : ι → VectorForm.Field 𝓘(ℝ,F) F) (p : P) :=
  FreeTwo.project V (fun i => fderiv ℝ (coordinateWord V (.leaf i)) p.1) p.1 p.2

theorem quad_smooth (V : ι → VectorForm.Field 𝓘(ℝ,F) F) :
    ContDiff ℝ ∞ (quad V).uncurry := by
  have g (i) : ContDiff ℝ ∞ (coordinateWord V (.leaf i)) :=
    contMDiff_vectorSpace_iff_contDiff.mp (V i).property
  have a : ContDiff ℝ ∞ (fun z : (P) × X => z.1.1) := contDiff_fst.comp contDiff_fst
  have b : ContDiff ℝ ∞ (fun z : (P) × X => z.1.2) := contDiff_snd.comp contDiff_fst
  exact (a.add (b.smul (ContDiff.sum fun i _ =>
    ((coord i).contDiff.comp contDiff_snd).smul ((g i).comp a)))).add
      ((b.pow 2).smul (ContDiff.sum fun i _ => ContDiff.sum fun j _ =>
        ((smooth_moment i j).comp contDiff_snd).smul
          ((((g j).fderiv_right (by simp)).comp a).clm_apply ((g i).comp a))))

theorem quad_error (V : ι → VectorForm.Field 𝓘(ℝ,F) F) (i : ι) (q : F × X) (a : ℝ) :
    errorTerm fields V (quad V) i q a =
      a • (coordinateWord V (.leaf i) (quad V (q.1,a) q.2) - coordinateWord V (.leaf i) q.1 -
      a • fderiv ℝ (coordinateWord V (.leaf i)) q.1 (FreeTwo.first (value V q.1) q.2)) := by
  unfold errorTerm quad
  change _ - fderiv ℝ (FreeTwo.project _ _ _ _) _ (FreeTwo.frame i q.2) = _
  rw [project_frame]
  simp only [FreeTwo.first,map_sum,map_smul,smul_sub,smul_add,smul_smul,sq,sub_sub]
  rfl
end
end LiYau.Varying
