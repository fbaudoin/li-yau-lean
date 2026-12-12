import LiYau.ModelEquation
import LiYau.FormCaloric

/-! # A local solution class on the one-point space -/

open MeasureTheory Set Metric Filter Topology

namespace LiYau.Model

/-- On a neighborhood of each time in K the equation is v' = vt = 0. -/
def LocalSol (K : Set (ℝ × Unit)) (v vt : ℝ → Unit → ℝ) : Prop :=
  ∀ t, (t,()) ∈ K → ∀ᶠ a in 𝓝 t, vt a () = 0 ∧ HasDerivAt (fun s => v s ()) 0 a

variable {K : Set (ℝ × Unit)} {v vt : ℝ → Unit → ℝ}

lemma local_of_global (h : S1.Sol K v vt) : LocalSol K v vt := by
  intro t _
  exact Eventually.of_forall fun a => ⟨h.1 a (), (hasDerivAt_const a (v 0 ())).congr_of_eventuallyEq
    (Eventually.of_forall fun s => h.2 s 0 ())⟩

noncomputable abbrev localClass : SolClass Unit :=
  { S1 with
    Sol := LocalSol
    sol_mono := fun h hs t ht => h t (hs ht)
    sol_cont := by
      intro K v vt h
      refine ⟨?_,?_,?_⟩
      · rintro ⟨t,⟨⟩⟩ ht
        exact (((h t ht).self_of_nhds.2.continuousAt).comp
          (continuous_fst.continuousAt (x := (t,())))).continuousWithinAt
      · exact continuousOn_const.congr (f := fun _ => (0:ℝ)) (by
          rintro ⟨t,⟨⟩⟩ ht
          exact (h t ht).self_of_nhds.1)
      · rintro ⟨t,⟨⟩⟩ ht
        exact (h t ht).self_of_nhds.2.congr_deriv (h t ht).self_of_nhds.1.symm
    sol_affine := by
      intro K v vt h c d t ht
      filter_upwards [h t ht] with a ha
      exact ⟨by simp [ha.1],by simpa using (ha.2.const_mul c).add_const d⟩
    sol_add := by
      intro K v vt u ut h g t ht
      filter_upwards [h t ht,g t ht] with a ha ga
      exact ⟨by simp [ha.1,ga.1],(ha.2.add ga.2).congr_deriv (zero_add _)⟩
    sol_dt := by
      intro K v vt h
      refine ⟨fun _ _ => 0,fun t ht => ?_⟩
      filter_upwards [(h t ht).eventually_nhds] with a ha
      exact ⟨rfl,(hasDerivAt_const a (0:ℝ)).congr_of_eventuallyEq (ha.mono fun _ hx => hx.1)⟩
    slice := by
      intro K v vt h t U _ hs x hx
      cases x
      exact (h t (hs ⟨rfl,hx⟩)).self_of_nhds.1
    sol_Floc := fun _ _ _ _ _ => trivial
    riemann := fun _ _ _ _ _ _ _ _ _ => by simp
    chain_log := fun _ _ _ _ _ _ => ae_of_all _ fun _ => by simp }

theorem accepts_regular_one : D1.AcceptsRegular localClass := by
  intro I U v vt hi _ h K hk t ht
  obtain ⟨hti,hu⟩ := hk ht
  have he : U = univ := eq_univ_of_forall (by rintro ⟨⟩; exact hu)
  subst U
  obtain ⟨hw,⟨w,rfl,rfl,hw'⟩,_⟩ := h
  have hc (k : ℕ) : ContinuousOn (fun s => w k s ()) I :=
    (hw' k).1.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun _ hx => ⟨hx,mem_univ _⟩)
  have hd (s : ℝ) (hs : s ∈ I) := (hw' 0).2 s hs () (mem_univ _)
  filter_upwards [hi.mem_nhds hti] with a ha
  have hz := derivative_zero_one hi hw (hc 0) (hc 1) hd a ha
  exact ⟨hz,(hd a ha).congr_deriv hz⟩

/-- Enlarge a closed interval at both ends before applying the mean value theorem. -/
lemma LocalSol.interval (h : LocalSol K v vt) {a b : ℝ} (hab : a ≤ b)
    (hs : ∀ t ∈ Icc a b, (t,()) ∈ K) :
    ∃ I : Set ℝ, IsOpen I ∧ Icc a b ⊆ I ∧ ∀ t ∈ I, v t () = v a () ∧ vt t () = 0 := by
  obtain ⟨l,_,hl,hleft⟩ := mem_nhds_iff_exists_Ioo_subset.mp (h a (hs a ⟨le_rfl,hab⟩))
  obtain ⟨_,r,hr,hright⟩ := mem_nhds_iff_exists_Ioo_subset.mp (h b (hs b ⟨hab,le_rfl⟩))
  have hz (t : ℝ) (ht : t ∈ Ioo l r) : vt t () = 0 ∧ HasDerivAt (fun s => v s ()) 0 t := by
    rcases lt_or_ge t a with hta | hta
    · exact hleft ⟨ht.1,hta.trans hl.2⟩
    rcases lt_or_ge b t with htb | htb
    · exact hright ⟨hr.1.trans htb,ht.2⟩
    exact (h t (hs t ⟨hta,htb⟩)).self_of_nhds
  have sub : Icc a b ⊆ Ioo l r := fun t ht => ⟨hl.1.trans_le ht.1,ht.2.trans_lt hr.2⟩
  refine ⟨_,isOpen_Ioo,sub,fun t ht => ⟨?_,(hz t ht).1⟩⟩
  exact isOpen_Ioo.is_const_of_deriv_eq_zero (f := fun s => v s ()) isPreconnected_Ioo
    (fun s hs => (hz s hs).2.differentiableAt.differentiableWithinAt)
    (fun s hs => (hz s hs).2.deriv) ht (sub ⟨le_rfl,hab⟩)

end LiYau.Model
