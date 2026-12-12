import LiYau.IntervalGreenWeak

/-! # Recovering form regularity from localized cosine tests -/

open MeasureTheory Set Filter Topology
namespace LiYau.Interval

/-- The identities obtained by testing against a cutoff times each cosine mode.
The third coefficient pairs with the derivative of the test. -/
def ModeEquation (A B C : H) : Prop :=
  ∀ n : ℕ, rate n * inner ℝ (form.j (mode n)) A =
    inner ℝ (form.j (mode n)) B + inner ℝ (grad (mode n)) C

lemma mode_zero_grad : grad (mode 0) = 0 := by
  apply Lp.ext
  filter_upwards [mode_grad 0] with x e
  simp [e,flux,freq]

lemma ModeEquation.zero_mean {A B C : H} (h : ModeEquation A B C) : (∫ x, B x) = 0 := by
  have i : inner ℝ (form.j (mode 0)) B = ∫ x, B x := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [mode_value 0] with x e
    simp [e,cosine,freq]
  simpa [i,mode_zero_grad,rate,freq] using (h 0).symm

lemma grad_prescribed (A D : H) :
    ∃ a : F, grad a = D ∧ inner ℝ (form.j (mode 0)) (form.j a) = inner ℝ (form.j (mode 0)) A := by
  obtain ⟨u,eu⟩ := grad_surjective D
  let c := inner ℝ (form.j (mode 0)) A - inner ℝ (form.j (mode 0)) (form.j u)
  have m : inner ℝ (form.j (mode 0)) (form.j (mode 0)) = 1 := by
    change form.mass (mode 0) (mode 0) = 1
    simp [mode_norm]
  refine ⟨u + c • mode 0,by rw [map_add,map_smul,mode_zero_grad,smul_zero,add_zero,eu],?_⟩
  rw [map_add,map_smul,inner_add_right,real_inner_smul_right,m]
  unfold c
  ring

theorem ModeEquation.recover {A B C : H} (h : ModeEquation A B C) :
    ∃ (a : F) (p : ℝ → ℝ), form.j a = A ∧ AbsolutelyContinuousOnInterval p 0 1 ∧
      p 0 = 0 ∧ p 1 = 0 ∧ (∀ᵐ (x : X) ∂volume, grad a x = p x + C x) ∧
      (∀ᵐ (x : X) ∂volume, deriv p x = -B x) := by
  obtain ⟨p,hp,hd,h0,h1⟩ := primitive (-B)
  have d : ∀ᵐ (x : X) ∂volume, deriv p x = (-B : H) x := hd.mono fun _ i => i.deriv
  have e : ⇑(-B) =ᵐ[volume] fun x => -B x := Lp.coeFn_neg B
  rw [integral_congr_ae e,integral_neg,h.zero_mean,neg_zero] at h1
  let pc : C(X,ℝ) := ⟨_,acContinuous hp⟩
  have v : ∀ᵐ (x : X) ∂volume, embed pc x = p x :=
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) volume pc
  obtain ⟨a,ea,m⟩ := grad_prescribed A (embed pc + C)
  refine ⟨a,p,?_,hp,h0,h1,?_,EventuallyEq.trans d e⟩
  · have eq : innerSL ℝ (form.j a) = innerSL ℝ A := by
      apply ContinuousLinearMap.ext_on (Submodule.dense_iff_topologicalClosure_eq_top.mpr mode_complete)
      rintro _ ⟨n,rfl⟩
      change inner ℝ (form.j a) (form.j (mode n)) = inner ℝ A (form.j (mode n))
      rw [real_inner_comm,real_inner_comm _ A]
      by_cases hn : n = 0
      · subst n; exact m
      have positive : 0 < rate n := by
        simpa [rate,freq] using rate_strict (Nat.pos_of_ne_zero hn)
      have t := neumann_parts hp h0 h1 d v (mode n)
      change inner ℝ (form.j (mode n)) (-B) + inner ℝ (embed pc) (grad (mode n)) = 0 at t
      rw [inner_neg_right,real_inner_comm (grad (mode n))] at t
      have i := mode_eigen n a
      rw [energy_eq,ea,inner_add_right] at i
      change _ = rate n * inner ℝ (form.j a) (form.j (mode n)) at i
      rw [real_inner_comm (form.j (mode n))] at i
      apply mul_left_cancel₀ positive.ne'
      rw [h n,← i]
      linarith
    exact ext_inner_right ℝ fun z => DFunLike.congr_fun eq z
  rw [ea]
  filter_upwards [Lp.coeFn_add (embed pc) C,v] with x i j
  rw [i,Pi.add_apply,j]

end LiYau.Interval
