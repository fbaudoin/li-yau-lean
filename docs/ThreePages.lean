import LiYau.Book.Family
import LiYau.MainTheorems

/-! Run with `lake env lean docs/ThreePages.lean` after building the library.
The book has three half-planes, so d = 1 is the dimension along the spine.
Use the optimal coefficient δ = 4. The last example varies the book and the scale. -/

open Set MeasureTheory Metric LiYau LiYau.FormData.IsDirichlet
namespace LiYau.Book

example (x : Point 3 1) {t : ℝ} (ht : 0 < t) :
    (∫ y, heat t x y ∂(μ 3 1)) = 1 ∧ entropyRate (μ 3 1) x ≤ 0 ∧
    (form 3 1).LocalDomain univ (fun w => heat t w x) ∧
    ∀ᵐ z ∂(μ 3 1), Real.sqrt ((dirichlet 3 1).localGamma (dominant 3 1)
      (fun w => heat t w x) z) ≤
        CBmain 10 4 (thetaA 10) / (Real.sqrt t * ((μ 3 1) (ball x (Real.sqrt t))).toReal) *
          Real.exp (-(dist z x ^ 2 / (CBmain 10 4 (thetaA 10) * t))) := by
  let h := dirichlet 3 1
  let d := dominant 3 1
  let m := intrinsic 3 1
  have K := isKernel 1 (by decide : 2 ≤ 3)
  have L := (sharp 1 (by decide : 2 ≤ 3) (by norm_num [threshold] : threshold 3 ≤ 4)).1
  rw [show cost 1 3 4 = 10 by norm_num [cost, dim]] at L
  refine ⟨Main.A_conservative h d m K (by norm_num) le_rfl (by norm_num) L ht x, ?_, ?_⟩
  · simpa only [Real.sqrt_zero] using Main.A_limsup h d m K (by norm_num) le_rfl (by norm_num) L x
  · simpa only [mul_zero,zero_mul,zero_sub] using
      Main.B_kernel_with_domain h d m K (by norm_num) le_rfl (by norm_num) L ht x

-- Recover uniform LY from the essential Poisson and Harnack estimates.
-- The same argument works for a singleton family of positive radii.
example (S : Set ℝ) :
    let h := dirichlet 3 1
    let d := dominant 3 1
    h.UniformElliptic d S ∧ h.UniformLocalLY d S := by
  let h := dirichlet 3 1
  let d := dominant 3 1
  let m := intrinsic 3 1
  have K := isKernel 1 (by decide : 2 ≤ 3)
  have L := (sharp 1 (by decide : 2 ≤ 3) (by norm_num [threshold] : threshold 3 ≤ 4)).1
  rw [show cost 1 3 4 = 10 by norm_num [cost, dim]] at L
  obtain ⟨A,δ,a,b,g⟩ := (K.LY_infinite_iff h d m).mpr ⟨10,4,by norm_num,by norm_num,L⟩
  have U : h.UniformLY d heat S := ⟨A,δ,a,b,fun R _ => g R (mem_univ R)⟩
  have phi := (Main.D_essential h d m K S).mp U
  have ly := (Main.D_essential h d m K S).mpr phi
  obtain ⟨B,Δ,c,e,w⟩ := Main.D_weak h d m K ly
  exact ⟨(Main.C h d m K S).1.mp ly,B,Δ,c,e,fun R i hr => (w R i hr).1⟩

-- A single doubling and Gaussian gradient constant works for all four books
-- (two or three pages, each a ray or a half-plane) and every positive radius.
example : ScaleTest.WithDoubling sample ScaleTest.Gaussian := by
  have ly : ScaleTest.LY sample := ⟨10, 4, by norm_num, by norm_num, sample_bound⟩
  obtain ⟨_, _, _, gaussian, _⟩ := Main.CD_family sample
  exact gaussian.mp ly

end LiYau.Book
