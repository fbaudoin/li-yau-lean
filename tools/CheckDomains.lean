import LiYau.Main

/-! Regression checks for the public form-domain conclusions in Theorems B and C.
Use only the main import. No Harnack or regularity hypotheses are added here. -/
open Set MeasureTheory Real Metric
namespace LiYau
open FormData.IsDirichlet
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [LocallyCompactSpace X] [SecondCountableTopology X] [BorelSpace X]
  [μ.Regular] [SigmaFinite μ] {D : FormData μ F} (h : D.IsDirichlet) (d : h.EnergyDominant)
  {R C A Λ δ t : ℝ} {p : ℝ → X → X → ℝ}

variable [CompleteSpace X] [μ.IsOpenPosMeasure] (m : h.Intrinsic d) (K : h.Kernel p)
include m K

-- Unfold the public implication itself. The same constant must work for all
-- radii and representatives, including membership on the entire doubled ball.
example (S : Set ℝ) (L : h.UniformLY d p S) :
    ∃ C ≥ 1, ∀ R ∈ S, 0 < R → VolumeBound μ R C ∧ h.HasPoincare d R C ∧
      ∀ (z : X) (r : ℝ), 0 < r → r ≤ R → ∀ u : X → ℝ,
        D.WeakPoisson (ball z (2*r)) u (fun _ => 0) →
        (∀ᵐ y ∂μ, y ∈ ball z (2*r) → 0 < u y) →
        D.LocalDomain (ball z (2*r)) (log ∘ u) ∧
        ∀ᵐ y ∂μ.restrict (ball z r), √(h.localGamma d (log ∘ u) y) ≤ C/r :=
  (Main.C h d m K S).1.mp L

example (S : Set ℝ) (L : h.UniformLY d p S) :
    ∃ C ≥ 1, ∀ R ∈ S, 0 < R → VolumeBound μ R C ∧
      ∀ t > 0, t ≤ R^2 → ∀ y, D.LocalDomain univ (fun w => p t w y) ∧
      ∀ᵐ x ∂μ, √(h.localGamma d (fun w => p t w y) x) ≤
        C / (√t * (μ (ball y (√t))).toReal) * exp (-(dist x y ^ 2 / (C*t))) :=
  (Main.C h d m K S).2.2.1.mp L

example (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ)
    (L : h.HasLY d p A Λ δ) (ht : 0 < t) (y : X) :
    D.LocalDomain univ (fun w => p t w y) :=
  (Main.B_kernel_with_domain h d m K hA hΛ hδ L ht y).1

example (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ)
    (L : h.HasLY d p A Λ δ) (ht : 0 < t) {a : F} {f : X → ℝ} (e : ⇑(D.j a) =ᵐ[μ] f) :
    D.LocalDomain univ f ∧ D.LocalDomain univ (fun z => ∫ y, p t z y * f y ∂μ) := by
  obtain ⟨hf, hp, _⟩ := Main.B_semigroup_with_domain h d m K hA hΛ hδ L ht e
  exact ⟨hf, hp⟩

example (L : h.HasLY d p A Λ δ) (hlt : δ < 1) : Subsingleton X :=
  Main.subsingleton_of_delta_lt_one h d m K L hlt

end LiYau
