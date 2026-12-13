import LiYau.TransportExtend

/-! # Reachable slices parametrized by controlled motions -/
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
open VectorField
local instance : IsManifold (𝓘(ℝ,E)) (minSmoothness ℝ 2) E := IsManifold.of_le (n:=∞) (by simp)
set_option backward.isDefEq.respectTransparency false
variable {Q : Submodule ℝ E} {ψ : E → E}

def Patch (V : ι → Field J E) (U : Set E) (x : E) (Q : Submodule ℝ E) :=
  ∃ (u : E) (ψ : E → E) (M : E × E → E), u ∈ Q ∧
    (mfderiv J J ψ u).IsInvertible ∧ (∀ᶠ z in 𝓝 u, ContMDiffAt J J ∞ ψ z) ∧
    Motion ν V U x u M ∧ (∀ᶠ z in 𝓝 u, z ∈ Q → ψ z = M (z,x))

variable {ν}

omit [BorelSpace E] [ν.IsAddHaarMeasure] in
theorem initial (j : x ∈ interior U) : Patch ν V U x ⊥ := by
  let ψ := fun y => x+y
  have p : ContDiff ℝ ∞ ψ := contDiff_const.add contDiff_id
  refine ⟨0,ψ,Prod.snd,Submodule.zero_mem _,?_,Eventually.of_forall (fun _ => p.contMDiff _),
    Motion.start V j,Eventually.of_forall (fun z i => by simp [ψ,show z = 0 from i])⟩
  rw [mfderiv_eq_fderiv]
  exact ⟨ContinuousLinearEquiv.refl ℝ E,((hasFDerivAt_id (𝕜 := ℝ) (0:E)).const_add x).fderiv.symm⟩

omit [MeasurableSpace E] [BorelSpace E] in
theorem local_flow (v : Field J E) (x : E) :
    ∃ G : ℝ × E → E, (∀ y, G (0,y) = y) ∧
      ∀ᶠ z in 𝓝 ((0:ℝ),x), ContDiffAt ℝ ∞ G z ∧ Tracks G v z := by
  let _ := FiniteDimensional.completeSpace ℝ E
  exact SmoothODE.flow (fun y => v.val y)
    (contMDiff_vectorSpace_iff_contDiff.mp v.property) x


theorem transverse (k : IsCompact U) (a : u ∈ Q)
    (c : ∀ᶠ z in 𝓝 u, ContMDiffAt J J ∞ ψ z)
    (m : Motion ν V U x u M) (d : ∀ᶠ z in 𝓝 u, z ∈ Q → ψ z = M (z,x))
    (i : ι) (o : mpullback J J ψ (V i).val u ∉ Q) :
    ∃ R, Q < R ∧ Patch ν V U x R := by
  have b : (mfderiv J J ψ u).IsInvertible := by
    by_contra j
    apply o
    rw [mpullback_apply,ContinuousLinearMap.inverse_of_not_isInvertible j]
    exact Q.zero_mem
  obtain ⟨L,R,l,p,n,h⟩ := slice_split (E := E) (P := Q) o a
  obtain ⟨G,g,j⟩ := local_flow (V i) (ψ u)
  have f := j.self_of_nhds
  have t : Tendsto R (𝓝 u) (𝓝 u) := by simpa [n] using R.continuous.continuousAt (x:=u) |>.tendsto
  let D := fun z => (L z,ψ (R z))
  have w : ∀ᶠ z in 𝓝 u, ContDiffAt ℝ ∞ D z := by
    filter_upwards [t.eventually c] with z v
    exact L.contDiff.contDiffAt.prodMk (v.contDiffAt.comp z R.contDiff.contDiffAt)
  have r : Tendsto D (𝓝 u) (𝓝 (0,ψ u)) := by
    simpa [D,p,n] using w.self_of_nhds.continuousAt.tendsto
  refine ⟨_,l,u,G ∘ D,_,by change R u ∈ Q; rwa [n],?_,?_,m.step k i g
    (by rw [← d.self_of_nhds a]; exact j) n p,?_⟩
  · have C : ContMDiffAt (ModelWithCorners.prod 𝓘(ℝ,ℝ) J) J ∞ G (0,ψ u) :=
      (contMDiffAt_iff_contDiffAt.mpr f.1).comp (f := id) ((0:ℝ),ψ u) ((contMDiffAt_prod_module_iff _).mpr
        ⟨contMDiffAt_fst,contMDiffAt_snd⟩ : ContMDiffAt (ModelWithCorners.prod 𝓘(ℝ,ℝ) J)
          𝓘(ℝ,ℝ × E) ∞ id ((0:ℝ),ψ u))
    exact slice_derivative_extend (v := V i) b c.self_of_nhds p n h C g
      (HasDerivAt.hasFDerivAt f.2).hasMFDerivAt
  · filter_upwards [w,r.eventually j] with z v y
    exact contMDiffAt_iff_contDiffAt.mpr (y.1.comp z v)
  filter_upwards [t.eventually d] with z v
  intro e
  simp [D,v e]


theorem full (k : IsCompact U) (l : x ∈ interior U) (b : ∀ y ∈ U, BracketRank V y) :
    Patch ν V U x ⊤ := by
  classical
  let D (n : ℕ) := ∃ Q : Submodule ℝ E, Patch ν V U x Q ∧ Module.finrank ℝ Q = n
  let N := Nat.findGreatest D (Module.finrank ℝ E)
  have m : D N := Nat.findGreatest_spec (Submodule.finrank_le (⊥ : Submodule ℝ E))
    ⟨_,initial l,rfl⟩
  obtain ⟨Q,h,e⟩ := m
  suffices q : Q = ⊤ by rwa [← q]
  obtain ⟨u,ψ,M,i,d,c,r,t⟩ := h
  apply slice_top i c d (b (ψ u) (by rw [t.self_of_nhds i]; exact interior_subset r.2.2.1))
  intro j
  filter_upwards [eventually_eventually_nhds.mpr c,r.near,eventually_eventually_nhds.mpr t]
    with z C R T
  intro w
  by_contra o
  obtain ⟨S,h,a⟩ := transverse k w C R T j o
  have v : Module.finrank ℝ S ≤ N := Nat.le_findGreatest S.finrank_le
    (show D (Module.finrank ℝ S) from ⟨S,a,rfl⟩)
  rw [← e] at v
  exact (Submodule.finrank_lt_finrank_of_lt h).not_ge v

end
end LiYau.VectorForm.Transport
