import LiYau.SobolevDual
import LiYau.SobolevSmooth

/-! # Fourier truncations and their convergence on Schwartz tests -/
open MeasureTheory FourierTransform TemperedDistribution
open scoped SchwartzMap ContDiff
namespace LiYau.Regularity
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
local notation "μ" => (volume : Measure E)
open Metric Set Filter Topology
local notation "H" => Lp ℂ 2 μ

def restrictBall (f : H) (n : ℕ) : H :=
  ((Lp.memLp f).indicator (measurableSet_closedBall (x := (0 : E))
    (ε := (n : ℝ))).nullMeasurableSet).toLp _

theorem restrictBall_eq (f : H) (n : ℕ) :
    (restrictBall f n : E → ℂ) =ᵐ[μ] (closedBall 0 (n : ℝ)).indicator f :=
  MemLp.coeFn_toLp _

theorem restrictBall_tendsto (f : H) :
    Tendsto (fun n => (restrictBall f n : 𝓢'(E,ℂ))) atTop (𝓝 (f : 𝓢'(E,ℂ))) := by
  apply PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.mpr
  intro φ
  simp only [Lp.toTemperedDistribution_apply, smul_eq_mul]
  have i := φ.memLp 2 (by simp) μ
  apply tendsto_integral_of_dominated_convergence (fun x => ‖φ x * f x‖)
    (fun n => i.aestronglyMeasurable.mul (Lp.aestronglyMeasurable _))
    (i.integrable_mul (Lp.memLp f)).norm
  · intro n
    filter_upwards [restrictBall_eq f n] with x a
    rw [Pi.mul_apply,a]
    by_cases b : x ∈ closedBall (0 : E) (n : ℝ) <;> simp [b]
    positivity
  filter_upwards [ae_all_iff.mpr (restrictBall_eq f)] with x a
  apply tendsto_const_nhds.congr'
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ‖x‖)] with n h
  rw [Pi.mul_apply,a n,indicator_of_mem (mem_closedBall.mpr (by simpa using h))]

def truncate (f : H) (n : ℕ) : H := 𝓕⁻ (restrictBall (𝓕 f) n)

theorem truncate_tendsto (f : H) :
    Tendsto (fun n => (truncate f n : 𝓢'(E,ℂ))) atTop (𝓝 (f : 𝓢'(E,ℂ))) := by
  have t := ((fourierInvCLM ℂ 𝓢'(E,ℂ)).continuous.tendsto _).comp (restrictBall_tendsto (𝓕 f))
  simpa only [Function.comp_def, fourierInvCLM_apply, Lp.fourierInv_toTemperedDistribution_eq,
    fourierInv_fourier_eq,truncate] using t

end
end LiYau.Regularity
