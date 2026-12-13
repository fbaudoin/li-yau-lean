import LiYau.CDFlow

/-! # Commuting the time derivative with a smooth flow derivative -/
open Set Filter Topology Real
open scoped Manifold ContDiff
namespace LiYau.Curvature
noncomputable section
variable {X : Type*} [MetricSpace X]
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [ChartedSpace H X]
  [IsManifold I ∞ X]
local notation "Fn" => X → ℝ
variable {J : Set ℝ} {u g : ℝ → X → ℝ} {s t a b N R c κ ρ : ℝ} {x : X}

variable {f v : X → ℝ}
set_option backward.isDefEq.respectTransparency false

namespace Flow
variable (V : Flow I X)


theorem mixed {F : ℝ × ℝ → ℝ} (l : ∀ s ∈ J, ∀ r, ContDiffAt ℝ ∞ F (s,r))
    (o : IsOpen J) (i : t ∈ J) :
    HasDerivAt (fun s => deriv (fun r => F (s,r)) 0)
      (deriv (fun r => deriv (fun s => F (s,r)) t) 0) t := by
  have b := ((l t i 0).fderiv_right (m:=1) (by simp)).differentiableAt one_ne_zero
  have a (s r : ℝ) := (hasDerivAt_id' s).prodMk (hasDerivAt_const s r)
  have d (s r : ℝ) := (hasDerivAt_const r s).prodMk (hasDerivAt_id' r)
  have p := (b.hasFDerivAt.comp_hasDerivAt (f:=fun s => (s,0)) t (a t 0)).clm_apply
    (hasDerivAt_const t ((0:ℝ),(1:ℝ)))
  have q := (b.hasFDerivAt.comp_hasDerivAt (f:=fun r => (t,r)) 0 (d t 0)).clm_apply
    (hasDerivAt_const 0 ((1:ℝ),(0:ℝ)))
  have w : (fun r => deriv (fun s => F (s,r)) t) =
      fun r => fderiv ℝ F (t,r) (1,0) := by
    funext r
    exact (((l t i r).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (a t r)).deriv
  erw [w,q.deriv]
  simp only [map_zero,add_zero] at p ⊢
  rw [(l t i 0).isSymmSndFDerivAt (by simp) (0,1) (1,0)]
  apply p.congr_of_eventuallyEq
  filter_upwards [o.mem_nhds i] with s h
  exact (((l s h 0).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 (d s 0)).deriv

omit [IsManifold I ∞ X] in
theorem time (l : Smooth I J u) (o : IsOpen J) (i : t ∈ J) (x : X) :
    HasDerivAt (fun s => V.diff (u s) x) (V.diff (timeD u t) x) t := by
  apply mixed (F:=fun z => u z.1 (V.act z.2 x)) _ o i
  intro s j r
  have c : ContMDiffAt 𝓘(ℝ,ℝ × ℝ) (𝓘(ℝ,ℝ).prod I) ∞
      (fun z => (z.1,V.act z.2 x)) (s,r) := by
    have e : ContMDiffAt 𝓘(ℝ,ℝ × ℝ) 𝓘(ℝ,ℝ) ∞ Prod.fst (s,r) :=
      contDiffAt_fst.contMDiffAt
    have a : ContMDiffAt 𝓘(ℝ,ℝ × ℝ) 𝓘(ℝ,ℝ) ∞ Prod.snd (s,r) :=
      contDiffAt_snd.contMDiffAt
    exact e.prodMk ((V.smooth _).comp _ (a.prodMk contMDiffAt_const))
  exact ((l s j _).comp (s,r) c).contDiffAt

end Flow
end
end LiYau.Curvature
