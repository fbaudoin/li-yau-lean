import LiYau.BookTraceDomain

/-! # Uniqueness of the weak boundary value via smooth extensions of spine tests -/
open Set Filter Topology MeasureTheory Metric Real
open scoped ENNReal NNReal
namespace LiYau.Book
noncomputable section
variable {N d : ℕ} {r s t v D A δ : ℝ} {same : Bool}
open WithLp
variable {u v w : Flat d}
variable {i j : Fin N}
variable {x y : Point N d}
variable {f g : Point N d → ℝ} {K L : ℝ≥0}
open scoped ContDiff
variable {G : Point N d → Flat d} {F φ : Flat d → ℝ} {D₀ : Flat d → Flat d}
local notation "τ" => (volume : Measure (Flat d))
local notation "σ" => (volume : Measure (Base d))
variable {T : Base d → ℝ}

theorem extend_edge {u : Base d → ℝ} (c : ContDiff ℝ ∞ u) (k : HasCompactSupport u) :
    ∃ φ : Flat d → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ φ ∘ edge = u := by
  let B : ContDiffBump (0:ℝ) := ⟨1,2,one_pos,by norm_num⟩
  let φ (x : Flat d) := u x.fst * B x.snd
  refine ⟨φ,(c.comp (fstL 2 ℝ (Base d) ℝ).contDiff).mul
    (B.contDiff.comp (sndL 2 ℝ (Base d) ℝ).contDiff),?_,?_⟩
  · apply HasCompactSupport.of_support_subset_isCompact
      ((k.isCompact.prod B.hasCompactSupport.isCompact).image (prod_continuous_toLp 2 (Base d) ℝ))
    intro x h
    have e := mul_ne_zero_iff.mp (show u x.fst * B x.snd ≠ 0 from h)
    exact ⟨x.ofLp,⟨subset_tsupport u e.1,subset_tsupport B e.2⟩,rfl⟩
  funext z
  change u z * B 0 = _
  rw [B.one_of_mem_closedBall (mem_closedBall_self B.rIn_pos.le),mul_one]

theorem edge_separates {S : Base d → ℝ} (a : MemLp T 2 volume) (b : MemLp S 2 volume)
    (h : ∀ φ : Flat d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ z, φ (edge z) * T z) = ∫ z, φ (edge z) * S z) : T =ᵐ[σ] S := by
  apply ae_eq_of_integral_contDiff_smul_eq (a.locallyIntegrable (by norm_num))
    (b.locallyIntegrable (by norm_num))
  intro u c k
  obtain ⟨φ,p,q,rfl⟩ := extend_edge c k
  exact h φ p q

theorem HasTrace.unique {S : Base d → ℝ} (a : HasTrace F D₀ T) (b : HasTrace F D₀ S) :
    T =ᵐ[σ] S := by
  apply edge_separates a.trace b.trace
  intro φ c k
  have e := (a.parts φ c k (normal d)).symm.trans (b.parts φ c k (normal d))
  simpa only [show (normal d).snd = 1 from rfl,one_mul,sub_right_inj] using e


variable [NeZero N]
def traceValue (a : Space N d) := (trace_exists a).choose

theorem traceValue_page (a : Space N d) (i : Fin N) :
    HasTrace (pull i (value N d a)) (pull i (slopeL N d a)) (traceValue a) :=
  (trace_exists a).choose_spec.2 i

def edgePair (φ : Flat d → ℝ) (c : ContDiff ℝ ∞ φ) (k : HasCompactSupport φ) :
    Lp ℝ 2 σ →L[ℝ] ℝ := (innerSL ℝ) ((edge_test c k).toLp _)

theorem edgePair_apply (c : ContDiff ℝ ∞ φ) (k : HasCompactSupport φ) (t : Lp ℝ 2 σ) :
    edgePair φ c k t = ∫ z, φ (edge z) * t z := by
  rw [edgePair,innerSL_apply_apply,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(edge_test c k).coeFn_toLp] with z h
  rw [h,Real.inner_apply,Function.comp_apply]

theorem edgePair_ext {a b : Lp ℝ 2 σ}
    (h : ∀ (φ : Flat d → ℝ) (c : ContDiff ℝ ∞ φ) (k : HasCompactSupport φ),
      edgePair φ c k a = edgePair φ c k b) : a = b := by
  apply Lp.ext
  apply edge_separates (Lp.memLp _) (Lp.memLp _)
  intro φ c k
  rw [← edgePair_apply c k,← edgePair_apply c k,h]


private theorem fixed_vec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : Continuous φ) (k : HasCompactSupport φ) (v : E) :
    MemLp (fun u => φ u • v) 2 (half d) :=
  (c.smul continuous_const).memLp_of_hasCompactSupport k.smul_right

theorem edgePair_linear (c : ContDiff ℝ ∞ φ) (k : HasCompactSupport φ) :
    ∃ B : Space N d →L[ℝ] ℝ, ∀ a, edgePair φ c k (traceValue a) = B a := by
  let v := normal d
  have g := fixed_vec c.continuous k v
  have l := test_mem c k (-v)
  let A := (innerSL ℝ (l.toLp _)).comp ((pull (0 : Fin N)).comp (value N d))
  let C := (innerSL ℝ (g.toLp _)).comp ((pull (0 : Fin N)).comp (slopeL N d))
  refine ⟨A-C,fun a => ?_⟩
  have x : A a = ∫ u, fderiv ℝ φ u (-v) * pull 0 (value N d a) u ∂half d := by
    unfold A
    rw [ContinuousLinearMap.comp_apply,innerSL_apply_apply,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [l.coeFn_toLp] with u e
    rw [e,Real.inner_apply]; rfl
  have y : C a = ∫ u, φ u * inner ℝ (pull 0 (slopeL N d a) u) v ∂half d := by
    unfold C
    rw [ContinuousLinearMap.comp_apply,innerSL_apply_apply,real_inner_comm,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [g.coeFn_toLp] with u e
    rw [e,real_inner_smul_right]; rfl
  rw [edgePair_apply,show (A-C) a = A a - C a from rfl,x,y,
    (traceValue_page a 0).parts φ c k v,show v.snd = 1 from rfl,one_mul,sub_sub_cancel]

def traceL (N d : ℕ) [NeZero N] : Space N d →L[ℝ] Lp ℝ 2 (volume : Measure (Base d)) :=
  LinearMap.mkContinuous
    { toFun := traceValue
      map_add' := by
        intro a b
        apply edgePair_ext
        intro φ c k
        obtain ⟨B,e⟩ := edgePair_linear (N := N) c k
        rw [map_add,e,e,e,map_add]
      map_smul' := by
        intro t a
        apply edgePair_ext
        intro φ c k
        obtain ⟨B,e⟩ := edgePair_linear (N := N) c k
        rw [map_smul,e,e,map_smul]; rfl }
    1 (fun a => by rw [one_mul]; exact (trace_exists a).choose_spec.1)


theorem traceL_norm (a : Space N d) : ‖traceL N d a‖ ≤ ‖a‖ :=
  (trace_exists a).choose_spec.1

theorem traceL_spec (a : Space N d) (i : Fin N) :
    HasTrace (⇑((form N d).j a) ∘ fold i) (⇑(slopeL N d a) ∘ fold i) (traceL N d a) :=
  (traceValue_page a i).congr (pull_ae i _).symm (pull_ae i _).symm EventuallyEq.rfl

theorem traceL_core {a : Space N d} (h : a.val ∈ core N d) (c : Continuous f)
    (e : ⇑(value N d a) =ᵐ[μ N d] f) :
    ⇑(traceL N d a) =ᵐ[σ] f ∘ spinePoint :=
  (traceValue_page a 0).unique (core_page h c e 0)

end
end LiYau.Book
