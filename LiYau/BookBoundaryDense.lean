import LiYau.BookBoundaryPair

/-! # Density of smooth restrictions, including convergence of boundary values -/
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
namespace Boundary
variable {a b : U d} {p q : P d} {z y : Z d}

theorem Smooth.sub (h : Smooth a p z) (m : Smooth b q y) : Smooth (a-b) (p-q) (z-y) := by
  obtain ⟨φ,c,k,e,r,s⟩ := h
  obtain ⟨ψ,l,o,f,g,t⟩ := m
  refine ⟨φ-ψ,c.sub l,k.sub o,(Lp.coeFn_sub _ _).trans (e.sub f),
    (Lp.coeFn_sub _ _).trans ((r.sub g).trans ?_),(Lp.coeFn_sub _ _).trans (s.sub t)⟩
  filter_upwards with x
  rw [Pi.sub_apply,gradient,gradient,gradient,fderiv_sub (c.differentiable (by simp) x)
    (l.differentiable (by simp) x),map_sub]

theorem Smooth.bound (h : Smooth a p z) : ‖z‖^2 ≤ ‖a‖^2 + ‖p‖^2 := by
  obtain ⟨φ,c,k,e,r,s⟩ := h
  obtain ⟨K,l⟩ := c.lipschitzWith_of_hasCompactSupport k (by simp)
  rw [norm_sq_ae e,norm_sq_ae r,norm_sq_ae s]
  exact trace_bound l k

theorem smooth_limit {A : ℕ → U d} {B : ℕ → P d} {C : ℕ → Z d}
    (m : ∀ n, Smooth (A n) (B n) (C n)) (u : Tendsto A atTop (𝓝 a))
    (v : Tendsto B atTop (𝓝 p)) :
    ∃ z : Z d, HasTrace a p z ∧ Tendsto C atTop (𝓝 z) := by
  have t := ((cauchySeq_iff_tendsto_dist_atTop_0.mp u.cauchySeq).pow 2).add
    ((cauchySeq_iff_tendsto_dist_atTop_0.mp v.cauchySeq).pow 2)
  have l : CauchySeq C := by
    apply cauchySeq_iff_tendsto_dist_atTop_0.mpr
    simp only [zero_pow (by decide : 2 ≠ 0),add_zero] at t
    have r := t.sqrt
    rw [sqrt_zero] at r
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) r
    apply le_sqrt_of_sq_le
    simp only [dist_eq_norm]
    exact ((m n.1).sub (m n.2)).bound
  obtain ⟨z,w⟩ := cauchySeq_tendsto_of_complete l
  exact ⟨z,HasTrace.closed (fun n => (m n).trace) u v w,w⟩

theorem full_smooth {u : Lp ℝ 2 τ} {G : Lp (Flat d) 2 τ}
    (h : (u,G) ∈ closure (Sobolev.TestPairs (Flat d))) :
    ∃ (A : ℕ → U d) (B : ℕ → P d) (C : ℕ → Z d),
      (∀ n, Smooth (A n) (B n) (C n)) ∧ Tendsto A atTop (𝓝 (topHalf d u)) ∧
        Tendsto B atTop (𝓝 (topHalf d G)) := by
  obtain ⟨w,m,t⟩ := mem_closure_iff_seq_limit.mp h
  have ex (n : ℕ) : ∃ z : Z d, Smooth (topHalf d (w n).1) (topHalf d (w n).2) z := by
    obtain ⟨φ,c,k,e,r⟩ := m n
    exact ⟨_,φ,c,k,topHalf_ae e,topHalf_ae r,(edge_test c k).coeFn_toLp⟩
  choose C e using ex
  exact ⟨_,_,C,e,((topHalf d).continuous.tendsto _).comp t.fst_nhds,
    ((topHalf d).continuous.tendsto _).comp t.snd_nhds⟩


theorem full_trace {u : Lp ℝ 2 τ} {G : Lp (Flat d) 2 τ}
    (h : Sobolev.WeakGradient (⇑u) (⇑G)) :
    ∃ z : Z d, HasTrace (topHalf d u) (topHalf d G) z := by
  have b := h.approx (Lp.memLp u) (Lp.memLp G)
  simp only [Lp.toLp_coeFn] at b
  obtain ⟨A,B,C,m,x,y⟩ := full_smooth b
  obtain ⟨z,e,_⟩ := smooth_limit m x y
  exact ⟨z,e⟩

theorem smooth_dense (h : HasTrace a p z) :
    ∃ (A : ℕ → U d) (B : ℕ → P d) (C : ℕ → Z d),
      (∀ n, Smooth (A n) (B n) (C n)) ∧ Tendsto A atTop (𝓝 a) ∧
        Tendsto B atTop (𝓝 p) ∧ Tendsto C atTop (𝓝 z) := by
  obtain ⟨F,G,u,v,w,l,r,_⟩ := h.join h
  obtain ⟨A,B,C,m,x,y⟩ := full_smooth (w.approx u v)
  rw [Lp.ext ((topHalf_ae u.coeFn_toLp).trans l)] at x
  rw [Lp.ext ((topHalf_ae v.coeFn_toLp).trans r)] at y
  obtain ⟨z',j,t⟩ := smooth_limit m x y
  rw [Lp.ext (j.unique h)] at t
  exact ⟨A,B,C,m,x,y,t⟩

theorem green (h : HasTrace a p z) (m : HasTrace b q y) (v : Flat d) :
    inner ℝ (dir v p) b + inner ℝ a (dir v q) = -v.snd * inner ℝ z y := by
  obtain ⟨A,B,C,r,u,w,t⟩ := smooth_dense m
  apply tendsto_nhds_unique_of_eventuallyEq
    ((tendsto_const_nhds.inner u).add
      (tendsto_const_nhds.inner (((dir v).continuous.tendsto q).comp w)))
    (tendsto_const_nhds.mul (tendsto_const_nhds.inner t))
  exact Eventually.of_forall fun n => trace_iff.mp h _ _ _ (r n) v

end Boundary

end
end LiYau.Book
