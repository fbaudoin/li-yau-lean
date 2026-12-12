import LiYau.IntervalStructure
import LiYau.IntervalOperator
import LiYau.CompactGenerator

/-! # The positive generator eigenvalues of the reflecting interval -/

open Real MeasureTheory Set
namespace LiYau.Interval

local instance : IsFiniteMeasure gradientKernel.μ :=
  inferInstanceAs (IsFiniteMeasure (volume : Measure X))

lemma orbit_eq_P (f : H) (t : ℝ) (ht : 0 ≤ t) : gradientKernel.orbit f t = P t f := by
  rcases ht.eq_or_lt with rfl|h
  · rw [P_zero]
    exact gradientKernel.orbit_zero f
  exact Lp.ext ((gradientKernel.orbit_ae f h).trans (P_ae h f).symm)

lemma symmetric_P (f g : H) {t : ℝ} (ht : 0 ≤ t) :
    inner ℝ f (P t g) = inner ℝ (P t f) g := by
  rcases ht.eq_or_lt with rfl|h
  · rw [P_zero,P_zero]
  have e := (gradientKernel.heat_pairing h (gradientKernel.lp_int f) (gradientKernel.lp_int g)).2
  rw [L2.inner_def,L2.inner_def]
  refine Eq.trans (integral_congr_ae ?_) (e.trans (integral_congr_ae ?_))
  · filter_upwards [P_ae h g] with x hx
    rw [hx,Real.inner_apply]
    rfl
  filter_upwards [P_ae h f] with x hx
  rw [hx,Real.inner_apply]
  rfl

lemma has_mode {u : H} (hu : u ≠ 0) : ∃ n, inner ℝ (form.j (mode n)) u ≠ 0 := by
  by_contra! h
  have e : innerSL ℝ u = 0 := by
    apply ContinuousLinearMap.ext_on (Submodule.dense_iff_topologicalClosure_eq_top.mpr mode_complete)
    rintro _ ⟨n,rfl⟩
    exact (real_inner_comm _ _).trans (h n)
  exact hu (inner_self_eq_zero.mp (show inner ℝ u u = 0 from DFunLike.congr_fun e u))

lemma orbit_mode (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    gradientKernel.orbit (form.j (mode n)) t = decay n t • form.j (mode n) :=
  (orbit_eq_P _ t ht).trans (P_mode ht n)

theorem positive_eigenvalues (r : ℝ) :
    r ∈ gradientKernel.PositiveEigenvalues ↔ ∃ n : ℕ, 0 < n ∧ r = rate n := by
  have d (n : ℕ) : HasDerivAt (decay n) (-rate n) 0 := by
    unfold decay
    simpa using ((hasDerivAt_id' (0:ℝ)).const_mul (-rate n)).exp
  constructor
  · rintro ⟨hr,v,hv,hd⟩
    let u : H := v
    have hu : u ≠ 0 := hv
    have hd' : HasDerivWithinAt (fun t => P t u) ((-r) • (u : H)) (Ici 0) 0 :=
      hd.congr (fun t ht => (orbit_eq_P u t ht).symm) (orbit_eq_P u 0 le_rfl).symm
    obtain ⟨n,hn⟩ := has_mode hu
    let a := form.j (mode n)
    have h := (hasDerivWithinAt_const (0:ℝ) (Ici 0) a).inner ℝ hd'
    simp only [inner_zero_left,add_zero,real_inner_smul_right] at h
    have e (t : ℝ) (ht : t ∈ Ici (0:ℝ)) :
        inner ℝ a (P t u) = decay n t * inner ℝ a u := by
      rw [symmetric_P _ _ ht,show P t a = decay n t • a from P_mode ht n,
        real_inner_smul_left]
    have k : HasDerivWithinAt (fun t => inner ℝ a (P t u))
        (-rate n * inner ℝ a u) (Ici 0) 0 :=
      ((d n).mul_const _).hasDerivWithinAt.congr e (e 0 (mem_Ici.mpr le_rfl))
    have b := (h.derivWithin (uniqueDiffWithinAt_Ici _)).symm.trans
      (k.derivWithin (uniqueDiffWithinAt_Ici _))
    have l : r = rate n := neg_injective (mul_right_cancel₀ hn b)
    refine ⟨n,Nat.pos_of_ne_zero ?_,l⟩
    intro z
    simp [z,rate,freq] at l
    exact hr.ne' l
  rintro ⟨n,hn,rfl⟩
  have p := rate_strict hn
  have h : 0 < rate n := by simpa [show rate 0 = 0 by simp [rate,freq]] using p
  refine ⟨h,form.j (mode n),fun e => mode_ne_zero n (injective (e.trans (map_zero _).symm)),?_⟩
  exact ((d n).smul_const _).hasDerivWithinAt.congr (fun _ ht => orbit_mode n ht)
    (orbit_mode n le_rfl)

theorem first_eigenvalue : IsLeast gradientKernel.PositiveEigenvalues (π^2) := by
  have h : π^2 = rate 1 := by simp [rate,freq]
  refine ⟨(positive_eigenvalues _).mpr ⟨1,by decide,h⟩,fun r hr => ?_⟩
  obtain ⟨n,hn,rfl⟩ := (positive_eigenvalues _).mp hr
  exact h.le.trans (rate_strict.monotone hn)

end LiYau.Interval
