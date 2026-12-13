import LiYau.TransportAction

/-! # Families of endpoints with a uniform integral displacement estimate -/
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

def Moves (V : ι → Field J E) (U W : Set E) (D : ℝ) (g : E → E) :=
  ∀ f : E → ℝ, ContDiff ℝ ∞ f →
    (∫ y in W, |f (g y) - f y| ∂ν) ≤ D * ∫ z in U, horizontalNorm V f z ∂ν

def Motion (V : ι → Field J E) (U : Set E) (x u : E) (M : E × E → E) :=
  (∀ᶠ z in 𝓝 (u,x), ContDiffAt ℝ ∞ M z) ∧ (part M (u,x)).IsInvertible ∧
  M (u,x) ∈ interior U ∧
  ∃ W ∈ 𝓝 x, IsCompact W ∧ ∃ D : ℝ, 0 ≤ D ∧
    ∀ᶠ a in 𝓝 u, ContinuousOn (fun y => M (a,y)) W ∧ Moves ν V U W D (fun y => M (a,y))

variable {ν}

omit [BorelSpace E] [ν.IsAddHaarMeasure] in
theorem Motion.start (V : ι → Field J E) (j : x ∈ interior U) :
    Motion ν V U x u Prod.snd := by
  refine ⟨Eventually.of_forall (fun _ => contDiffAt_snd),?_,j,_,closedBall_mem_nhds x one_pos,
    isCompact_closedBall _ _,0,le_rfl,Eventually.of_forall fun _ => ⟨continuousOn_id,fun _ _ => by simp⟩⟩
  have t := (part_spec (F := Prod.snd) (z := (u,x)) contDiffAt_snd).fderiv
  rw [← t]
  exact ⟨ContinuousLinearEquiv.refl ℝ E,(hasFDerivAt_id x).fderiv.symm⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem part_trace (c : ContDiffAt ℝ ∞ M (u,x)) (g : ∀ y, G (0,y) = y)
    (d : ContDiffAt ℝ ∞ (traceMap G M) ((0,u),x)) :
    part (traceMap G M) ((0,u),x) = part M (u,x) := by
  rw [← (part_spec d).fderiv,← (part_spec c).fderiv]
  simp [traceMap,g]

omit [FiniteDimensional ℝ E] in
theorem smaller {D : ℝ} {S : Set E} {g : E → E} (h : Moves ν V U W D g)
    (k : IsCompact W) (p : S ⊆ W) (c : ContinuousOn g W) : Moves ν V U S D g := by
  intro f d
  exact le_trans (setIntegral_mono_set
    (((d.continuous.comp_continuousOn c).sub d.continuous.continuousOn).abs.integrableOn_compact k)
    (ae_of_all _ fun _ => abs_nonneg _) (Eventually.of_forall p)) (h f d)


omit [FiniteDimensional ℝ E] in
theorem append {D C : ℝ} {a b : E → E} (h : Moves ν V U W D a)
    (k : IsCompact W) (p : ContinuousOn a W) (q : ContinuousOn b W)
    (t : ∀ f : E → ℝ, ContDiff ℝ ∞ f →
      (∫ y in W, |f (b y) - f (a y)| ∂ν) ≤ C * ∫ z in U, horizontalNorm V f z ∂ν) :
    Moves ν V U W (C+D) b := by
  intro f c
  have i := c.continuous.comp_continuousOn p
  have j := c.continuous.comp_continuousOn q
  rw [add_mul]
  refine le_trans ?_ (add_le_add (t f c) (h f c))
  have m : IntegrableOn (fun y => |f (b y) - f (a y)|) W ν := (j.sub i).abs.integrableOn_compact k
  have n : IntegrableOn (fun y => |f (a y) - f y|) W ν :=
    (i.sub c.continuous.continuousOn).abs.integrableOn_compact k
  rw [← integral_add m n]
  exact integral_mono ((j.sub c.continuous.continuousOn).abs.integrableOn_compact k)
    (m.add n) (fun y => abs_sub_le _ (f (a y)) _)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem regular_trace
    (c : ∀ᶠ z in 𝓝 (u,x), ContDiffAt ℝ ∞ M z) {v : Field J E}
    (j : ∀ᶠ z in 𝓝 ((0:ℝ),M (u,x)), ContDiffAt ℝ ∞ G z ∧ Tracks G v z) :
    ∀ᶠ z in 𝓝 (((0:ℝ),u),x), ContDiffAt ℝ ∞ (traceMap G M) z ∧
      Tracks G v (z.1.1,M (z.1.2,z.2)) := by
  let R : (ℝ × E) × E → E × E := fun z => (z.1.2,z.2)
  have d : ContDiff ℝ ∞ R := (contDiff_snd.comp contDiff_fst).prodMk contDiff_snd
  have k : Tendsto R (𝓝 ((0,u),x)) (𝓝 (u,x)) := d.continuous.continuousAt
  have a : ContinuousAt (fun z : (ℝ × E) × E => (z.1.1,M (R z))) ((0,u),x) :=
    (continuousAt_fst.comp continuousAt_fst).prodMk
      (c.self_of_nhds.continuousAt.tendsto.comp k)
  filter_upwards [a.eventually j,k.eventually c] with z h m
  exact ⟨h.1.comp z ((contDiffAt_fst.comp z contDiffAt_fst).prodMk
    (m.comp z d.contDiffAt)),h.2⟩

end
end LiYau.VectorForm.Transport
