import LiYau.IntervalCompactLoss
import LiYau.IntervalTraceDomain

/-! # Passing from compact support to zero trace by normal contractions -/

open Real MeasureTheory Set Filter Topology
namespace LiYau.Interval

variable {U : Set X} {a : F}

theorem ZeroTrace.approx (z : ZeroTrace U a) {ε : ℝ} (he : 0 < ε) :
    ∃ (v : F) (g : X → ℝ), Continuous g ∧ tsupport g ⊆ U ∧ ⇑(form.j v) =ᵐ[volume] g ∧
      form.energy v v ≤ form.energy a a ∧ ‖form.j v - form.j a‖ ≤ ε := by
  obtain ⟨f,c,e,b⟩ := z
  let T := fun s : ℝ => min (s+ε) (max 0 (s-ε))
  have p : LipschitzWith 1 (fun s : ℝ => s + ε) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp [Real.dist_eq]
  have m : LipschitzWith 1 (fun s : ℝ => s - ε) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp [Real.dist_eq]
  have l : LipschitzWith 1 T := p.min ((LipschitzWith.const 0).max m)
  obtain ⟨v,hv,d⟩ := contraction a l
  change ⇑(form.j v) =ᵐ[volume] (fun y => T (form.j a y)) at hv
  refine ⟨v,T ∘ f,l.continuous.comp c,?_,hv.trans (e.mono fun _ h => congrArg T h),d,?_⟩
  · have s : Function.support (T ∘ f) ⊆ {x | ε ≤ |f x|} := by
      intro x hx
      change ε ≤ |f x|
      by_contra! h
      rw [abs_lt] at h
      exact hx (show T (f x) = 0 by
        unfold T
        rw [max_eq_left (by linarith : f x - ε ≤ 0),
          min_eq_right (by linarith : 0 ≤ f x + ε)])
    refine (closure_minimal s (isClosed_le continuous_const c.abs)).trans ?_
    intro x hx
    by_contra h
    change ε ≤ |f x| at hx
    simp [b x h,he.not_ge] at hx
  rw [← sq_le_sq₀ (norm_nonneg _) he.le,norm_sq]
  have k : (∫ _ : X, ε^2) = ε^2 := by simp
  refine le_trans (integral_mono_ae (Lp.memLp (form.j v - form.j a)).integrable_sq
    (integrable_const _) ?_) k.le
  filter_upwards [Lp.coeFn_sub (form.j v) (form.j a),hv] with x hx h
  rw [hx,Pi.sub_apply,h,sq_le_sq,abs_of_pos he,abs_le]
  simp only [T,min_def,max_def]
  split_ifs <;> constructor <;> linarith

theorem ZeroTrace.bounded (z : ZeroTrace U a) (ho : IsOpen U) :
    (part_subHeat ho).BoundedLoss (form.j a) (form.energy a a) := by
  let r := fun n : ℕ => (1:ℝ) / 2^n
  choose v g c s e d l using fun n => z.approx (show 0 < r n by unfold r; positivity)
  have p : Tendsto (fun n => form.j (v n)) atTop (𝓝 (form.j a)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) l
      (tendsto_nhdsWithin_iff.mp (dyadic_limit zero_lt_one)).1
  intro t ht
  apply le_of_tendsto' (((part_subHeat ho).loss_continuous t).tendsto _ |>.comp p)
  intro n
  exact ((part_subHeat ho).bounded_of_limit _ (part_compact_limit ho (c n) (s n) (e n)) t ht).trans
    (mul_le_mul_of_nonneg_left (d n) ht.le)

lemma ZeroTrace.abs (z : ZeroTrace U a) :
    ∃ b : F, form.j b = |form.j a| ∧ ZeroTrace U b := by
  obtain ⟨f,c,e,h⟩ := z
  obtain ⟨b,hb,_⟩ := contraction a (show LipschitzWith 1 (fun x : ℝ => |x|) from
    LipschitzWith.of_dist_le_mul fun x y => by simpa [Real.dist_eq] using abs_abs_sub_abs_le_abs_sub x y)
  change ⇑(form.j b) =ᵐ[volume] (fun y => |form.j a y|) at hb
  exact ⟨b,Lp.ext (hb.trans (Lp.coeFn_abs _).symm),fun x => |f x|,c.abs,
    hb.trans (e.mono fun _ l => congrArg (fun r : ℝ => |r|) l),fun y hy => by simp [h y hy]⟩

end LiYau.Interval
