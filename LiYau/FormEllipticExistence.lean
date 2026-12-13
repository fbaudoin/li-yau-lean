import LiYau.FormKernelExistence
import LiYau.FormTheoremCD
import LiYau.FormWeakIffLY
import LiYau.FormPositiveIff

/-! # Constructing the kernel and representing weak solutions from elliptic data alone -/
open Set Filter Topology MeasureTheory Real Metric
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} (h : D.IsDirichlet)
variable [LocallyCompactSpace X] [SecondCountableTopology X] [BorelSpace X]
  [μ.Regular] [SigmaFinite μ] (d : h.EnergyDominant)
variable {M N R C A δ c : ℝ} {p : ℝ → X → X → ℝ}
variable {r s t : ℝ} {a : F} {o : X}
variable (m : h.Intrinsic d) [CompleteSpace X] [μ.IsOpenPosMeasure]
open Regularity
include m
variable {S : Set ℝ}


omit m [CompleteSpace X] [LocallyCompactSpace X] [SecondCountableTopology X]
    [μ.Regular] [SigmaFinite μ] in
theorem Kernel.unique_positive_time {q : ℝ → X → X → ℝ} (K : h.Kernel p)
    (J : h.Kernel q) : EqOn p q (Ioi 0) := by
  intro t ht
  have a : 0 < t/2 := half_pos ht
  have e (x : X) : K.row (t/2) x = J.row (t/2) x := by
    apply ext_inner_left ℝ
    intro v
    exact congrFun (Measure.eq_of_ae_eq ((K.heat_version a v).symm.trans (J.heat_version a v))
      (continuous_const.inner (K.row_continuous a)) (continuous_const.inner (J.row_continuous a))) x
  funext x y
  have b := K.row_inner a a x y
  rw [e,e,J.row_inner a a,add_halves] at b
  exact b.symm

def UniformWeakLY (S : Set ℝ) : Prop :=
  ∃ A δ : ℝ, 0 < A ∧ 1 ≤ δ ∧ ∀ R ∈ S, 0 < R → h.WeakLY d A (A/R^2) δ

variable [Nonempty X]

theorem Kernel.uniform_weak_iff (K : h.Kernel p) :
    h.UniformLY d p S ↔ h.UniformWeakLY d S := by
  unfold UniformLY UniformWeakLY
  exact exists_congr fun A => exists_congr fun δ => and_congr_right fun a =>
    and_congr_right fun i => forall_congr' fun R => forall_congr' fun _ =>
      forall_congr' fun _ => K.weak_LY_iff d m a (by positivity) (zero_lt_one.trans_le i)

omit [Nonempty X] in
theorem elliptic_kernel_iff (s : ∃ R ∈ S, 0 < R) :
    h.UniformElliptic d S ↔ ∃ p, h.Kernel p ∧ h.UniformLY d p S := by
  constructor
  · intro l
    obtain ⟨R,j,r⟩ := s
    obtain ⟨C,c,g⟩ := l
    obtain ⟨Dbl,P,_⟩ := g R j r
    obtain ⟨p,K,_⟩ := h.kernel_from_VD_PI d m c Dbl (zero_le_one.trans c) P r
    exact ⟨p,K,(K.LY_iff_elliptic h d m).mpr ⟨C,c,g⟩⟩
  rintro ⟨p,K,u⟩
  exact (K.LY_iff_elliptic h d m).mp u

theorem elliptic_representation (s : ∃ R ∈ S, 0 < R) (l : h.UniformElliptic d S) :
    ∃ p, h.Kernel p ∧ h.UniformLY d p S ∧ h.UniformWeakLY d S ∧
      ∀ I : Set ℝ, IsOpen I → OrdConnected I → (∀ᶠ s in 𝓝[>] (0:ℝ), s ∈ I) →
        (∀ t ∈ I, 0 < t) → ∀ v : ℝ → X → ℝ,
        (D.Weak I univ v ∧ Positive μ (I ×ˢ univ) v ↔ Kernel.FinitePotentials μ p I v) ∧
        (D.Weak I univ v → Positive μ (I ×ˢ univ) v →
          ∃! ν : Measure X, Kernel.PositiveTrace μ p I v ν) := by
  obtain ⟨p,K,u⟩ := (h.elliptic_kernel_iff d m s).mp l
  refine ⟨p,K,u,(K.uniform_weak_iff h d m).mp u,?_⟩
  obtain ⟨R,j,r⟩ := s
  obtain ⟨A,δ,a,i,g⟩ := u
  have b : 0 ≤ A/R^2 := by positivity
  have z := zero_lt_one.trans_le i
  exact fun _ o c y t _ => ⟨K.positive_iff h d m a b z (g R j r) o c y t,
    K.positive_trace h d m a b z (g R j r) o c y t⟩

/-- Under doubling and Poincaré at just one scale, the four conditions
below are equivalent uniformly over any chosen family of scales. -/
theorem weak_equivalences (hc : 1 ≤ c) (Dbl : VolumeBound μ R c)
    (hC : 0 ≤ C) (P : h.HasPoincare d R C) (r : 0 < R) (S : Set ℝ) :
    letI : ProperSpace X := h.intrinsic_proper d m
    (h.UniformWeakLY d S ↔ h.UniformElliptic d S) ∧
    (h.UniformWeakLY d S ↔ h.UniformHub d S) ∧
    (h.UniformWeakLY d S ↔ h.UniformHG d S) ∧
    (h.UniformWeakLY d S ↔ h.UniformLocalLY d S) := by
  obtain ⟨_,K,_⟩ := h.kernel_from_VD_PI d m hc Dbl hC P r
  let : ProperSpace X := h.intrinsic_proper d m
  rw [← K.uniform_weak_iff h d m]
  exact ⟨K.LY_iff_elliptic h d m,K.theoremD h d m S⟩

end
end LiYau.FormData.IsDirichlet
