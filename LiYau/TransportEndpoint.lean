import LiYau.TransportSlice

/-! # A controlled endpoint map of full rank in the flow parameters -/
open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau.VectorForm.Transport
noncomputable section
variable {E P ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P] {x : E} {s : P} {F : P × E → E}
  {U W : Set E}
local notation "J" => 𝓘(ℝ,E)
variable [MeasurableSpace E] [BorelSpace E] (ν : Measure E) [ν.IsAddHaarMeasure]
variable [Fintype ι] {V : ι → Field 𝓘(ℝ,E) E} {u : E}
  {M : E × E → E} {G : ℝ × E → E}
local notation "τ" => (volume : Measure ℝ)

def endpoint (M : E × E → E) (z : E × E) := (M z,z.2)

omit [MeasurableSpace E] [BorelSpace E] in
theorem regular_endpoint (c : ContDiffAt ℝ ∞ M (u,x))
    (h : (fderiv ℝ (fun a => M (a,x)) u).IsInvertible) :
    (fderiv ℝ (endpoint M) (u,x)).IsInvertible := by
  obtain ⟨L,l⟩ := h
  have t := (c.differentiableAt (by simp)).hasFDerivAt
  have v := t.comp u ((hasFDerivAt_id (𝕜 := ℝ) u).prodMk (hasFDerivAt_const (𝕜 := ℝ) x u))
  simp only [Function.comp_def,id_eq] at v
  rw [v.fderiv] at l
  unfold endpoint
  rw [(t.prodMk hasFDerivAt_snd).fderiv]
  apply invert
  rintro ⟨a,y⟩ ⟨b,z⟩ i
  have e : y = z := congrArg Prod.snd i
  subst z
  have j : fderiv ℝ M (u,x) (a,y) = fderiv ℝ M (u,x) (b,y) := congrArg Prod.fst i
  have r : L (a-b) = 0 := by
    change (L : E →L[ℝ] E) _ = _
    rw [l]
    change fderiv ℝ M (u,x) (a-b,0) = _
    rw [show (a-b,0) = ((a,y) - (b,y) : E × E) by simp,map_sub,j,sub_self]
  rw [sub_eq_zero.mp (L.map_eq_zero_iff.mp r)]

variable {ν}

theorem reachable (k : IsCompact U) (l : x ∈ interior U) (b : ∀ y ∈ U, BracketRank V y) :
    ∃ (M : E × E → E) (u : E), Motion ν V U x u M ∧
      (fderiv ℝ (endpoint M) (u,x)).IsInvertible := by
  obtain ⟨a,ψ,N,_,j,_,r,t⟩ := full (ν := ν) k l b
  refine ⟨N,a,r,regular_endpoint r.1.self_of_nhds ?_⟩
  have e : ψ =ᶠ[𝓝 a] fun y => N (y,x) := t.mono fun _ h => h Submodule.mem_top
  rw [← e.fderiv_eq]
  rw [mfderiv_eq_fderiv] at j
  exact j

end
end LiYau.VectorForm.Transport
