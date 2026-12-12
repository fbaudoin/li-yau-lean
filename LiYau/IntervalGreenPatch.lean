import LiYau.IntervalGreenModes

/-! # Localization of the distributional Green equation -/

open MeasureTheory Set Filter Topology
namespace LiYau.Interval

variable {U V : Set X} {v b χ d q : X → ℝ} {A B C : H}

lemma cutoff_mode (p : generator χ d) (e : slopeD χ =ᵐ[volume] q) (n : ℕ) :
    generator (fun x => χ x * cosine n x)
      (fun x => χ x * (-rate n * cosine n x) + cosine n x * d x + 2 * (q x * flux n x)) := by
  have i : generator (fun x : X => cosine n x) (fun x => -rate n * cosine n x) := by
    refine ⟨mode n,_,mode_value n,?_,mode_poisson n⟩
    exact (Lp.coeFn_smul _ _).trans ((mode_value n).mono fun _ j => congrArg (-rate n * ·) j)
  have l : slopeD (fun x : X => cosine n x) =ᵐ[volume] fun x => flux n x :=
    (slopeD_form (u := mode n) (mode_value n)).trans (mode_grad n)
  apply (p.product i).congr EventuallyEq.rfl
  filter_upwards [e,l] with x a c
  rw [cross,a,c]

lemma Tested.modes (h : Tested U v b) (iv : MemLp v 2 volume) (ib : MemLp b 2 volume)
    (p : generator χ d) (c : Continuous χ) (cd : Continuous d) (cq : Continuous q)
    (e : slopeD χ =ᵐ[volume] q) (hs : tsupport χ ⊆ U)
    (ea : ⇑A =ᵐ[volume] fun x => χ x * v x)
    (eb : ⇑B =ᵐ[volume] fun x => χ x * b x + d x * v x)
    (ec : ⇑C =ᵐ[volume] fun x => 2 * q x * v x) : ModeEquation A B C := by
  intro n
  let f := fun x : X => χ x * cosine n x
  let g := fun x : X => χ x * (-rate n * cosine n x) + cosine n x * d x + 2 * (q x * flux n x)
  have cc : Continuous (fun x : X => cosine n x) := (cosMap n).continuous
  have cf : Continuous f := c.mul cc
  have cf' : Continuous (fun x : X => flux n x) := (flux_cont n).comp continuous_subtypeVal
  have cg : Continuous g := (c.mul (continuous_const.mul cc) |>.add (cc.mul cd)).add
    (continuous_const.mul (cq.mul cf'))
  have z := h f g cf cg (cutoff_mode p e n) (tsupport_mul_subset_left.trans hs)
  have i {u r : X → ℝ} (m : MemLp u 2 volume) (cr : Continuous r) :
      Integrable (fun x => u x * r x) volume :=
    m.integrable_mul (cr.memLp_of_hasCompactSupport (p := 2) (HasCompactSupport.of_compactSpace _))
  rw [← integral_add (i iv cg) (i ib cf)] at z
  have j (u r : H) : Integrable (fun x => u x * r x) volume :=
    (Lp.memLp u).integrable_mul (Lp.memLp r)
  have r (u l : H) : inner ℝ l u = ∫ x, u x * l x := by rw [L2.inner_def]; rfl
  erw [r,r,r,← integral_const_mul,← integral_add (j B _) (j C _),← sub_eq_zero,
    ← integral_sub ((j A _).const_mul _) ((j B _).add (j C _)),← neg_zero,← z,← integral_neg]
  apply integral_congr_ae
  filter_upwards [ea,eb,ec,mode_value n,mode_grad n] with x a b' c' r' l
  simp only [Pi.add_apply,a,b',c',r',l,f,g]
  ring

lemma memLp_cont_mul (c : Continuous χ) (i : MemLp v 2 volume) :
    MemLp (fun x => χ x * v x) 2 volume :=
  (bounded_factor c (i.toLp _)).ae_eq
    (i.coeFn_toLp.mono fun _ e => congrArg (_ * ·) e)

theorem Tested.patch (h : Tested U v b) (iv : MemLp v 2 volume) (ib : MemLp b 2 volume)
    (ho : IsOpen U) (hv : IsOpen V) (hs : closure V ⊆ U) :
    ∃ (a : F) (p : ℝ → ℝ), Matches V a v ∧ AbsolutelyContinuousOnInterval p 0 1 ∧
      p 0 = 0 ∧ p 1 = 0 ∧
      ∀ᵐ (x : X) ∂volume.restrict V, grad a x = p x ∧ deriv p x = -b x := by
  obtain ⟨χ,⟨c,d,cd,i⟩,s,j,_⟩ := core_cutoff ho hs
  obtain ⟨q,cq,e⟩ := i.slope_cont
  have ma := memLp_cont_mul c iv
  have mb := (memLp_cont_mul c ib).add (memLp_cont_mul cd iv)
  have mc := memLp_cont_mul (continuous_const.mul cq) iv (χ := fun x => 2 * q x)
  obtain ⟨a,p,ea,hp,h0,h1,eg,ed⟩ :=
    (h.modes iv ib i c cd cq e s ma.coeFn_toLp mb.coeFn_toLp mc.coeFn_toLp).recover
  refine ⟨a,p,?_,hp,h0,h1,?_⟩
  · unfold Matches
    rw [ea]
    filter_upwards [ae_restrict_of_ae ma.coeFn_toLp,ae_restrict_mem hv.measurableSet] with x ex hx
    rw [ex,j x hx,one_mul]
  have z := i.locality hv j
  obtain ⟨u,_,eu,_⟩ := i
  have l := grad_local u hv (c := 1) (eu.mono fun x i hx => i.trans (j x hx))
  filter_upwards [ae_restrict_of_ae eg,ae_restrict_of_ae ed,ae_restrict_of_ae mb.coeFn_toLp,
    ae_restrict_of_ae mc.coeFn_toLp,ae_restrict_of_ae e,ae_restrict_of_ae (slopeD_form eu),
    ae_restrict_of_ae l,z,ae_restrict_mem hv.measurableSet] with x g d' m n r f k z' hx
  simp [g,d',m,n,← r,f,k hx,z',j x hx]

end LiYau.Interval
