import LiYau.Lie.Hormander

/-! # Stratification by successive brackets with the first layer -/
open Set
namespace LiYau.Horizontal
noncomputable section
variable {L ι : Type*} [LieRing L] [LieAlgebra ℝ L] {V : ι → L} {s : ℕ}


/-- Layer number n in Lean has weight n+1. The family V spans the first layer. -/
structure Stratification (V : ι → L) (s : ℕ) where
  layer : ℕ → Submodule ℝ L
  first : layer 0 = Submodule.span ℝ (range V)
  step : ∀ n < s, layer (n+1) =
    Submodule.span ℝ {z | ∃ x ∈ layer 0, ∃ y ∈ layer n, ⁅x,y⁆ = z}
  last : layer s = ⊥
  direct : DirectSum.IsInternal (fun i : Fin s => layer i.val)

namespace Stratification
variable (G : Stratification V s)
include G

theorem generate : LieSubalgebra.lieSpan ℝ L (range V) = ⊤ := by
  let M := LieSubalgebra.lieSpan ℝ L (range V)
  have f : G.layer 0 ≤ M.toSubmodule := by
    rw [G.first]
    exact Submodule.span_le.mpr LieSubalgebra.subset_lieSpan
  have t (n : ℕ) (p : n < s) : G.layer n ≤ M.toSubmodule := by
    induction n with
    | zero => exact f
    | succ n ih =>
      rw [G.step n (by omega)]
      apply Submodule.span_le.mpr
      rintro _ ⟨x,h,y,k,rfl⟩
      exact M.lie_mem (f h) (ih (by omega) k)
  have j : ⊤ ≤ M.toSubmodule := by
    rw [← G.direct.submodule_iSup_eq_top]
    exact iSup_le fun i => t i.val i.isLt
  exact top_unique fun _ _ => j trivial

theorem horiz (i : ι) : V i ∈ G.layer 0 := by
  rw [G.first]
  exact Submodule.subset_span (mem_range_self i)

variable [FiniteDimensional ℝ L]

abbrev Index := Σ i : Fin s, Fin (Module.finrank ℝ (G.layer i.val))

def basis : Module.Basis G.Index ℝ L :=
  G.direct.collectedBasis fun i => Module.finBasis ℝ (G.layer i.val)

def dimension := ∑ i : Fin s, (i.val+1) * Module.finrank ℝ (G.layer i.val)

omit [FiniteDimensional ℝ L] in
theorem weight_sum : (∑ i : G.Index, (i.1.val + 1)) = G.dimension := by
  rw [Fintype.sum_sigma]
  simp [dimension,Nat.mul_comm]

def dil (r : ℝ) : L →ₗ[ℝ] L :=
  G.basis.constr ℝ fun i => r^(i.1.val+1) • G.basis i

theorem dil_basis (r : ℝ) (i : G.Index) :
    G.dil r (G.basis i) = r^(i.1.val+1) • G.basis i := by
  simp [dil]

theorem dil_layer (r : ℝ) {n : ℕ} (p : n ≤ s) {x : L} (h : x ∈ G.layer n) :
    G.dil r x = r^(n+1) • x := by
  rcases p.eq_or_lt with e|a
  · subst n
    rw [G.last,Submodule.mem_bot] at h
    simp [h]
  rw [← G.basis.sum_repr x]
  rw [map_sum,Finset.smul_sum]
  apply Finset.sum_congr rfl
  rintro ⟨i,j⟩ _
  by_cases k : (⟨n,a⟩ : Fin s) = i
  · subst i
    rw [map_smul,G.dil_basis,smul_comm]
  have z : G.basis.repr x ⟨i,j⟩ = 0 :=
    G.direct.collectedBasis_repr_of_mem_ne (fun i => Module.finBasis ℝ (G.layer i.val)) k h
  simp [z]

end Stratification
end
end LiYau.Horizontal
