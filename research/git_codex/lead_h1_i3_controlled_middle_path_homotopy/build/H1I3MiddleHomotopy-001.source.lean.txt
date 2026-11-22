import H1I3MiddleControl

noncomputable section
open Set Function Filter Topology TopologicalSpace
open scoped ContinuousMap
namespace Poincare4D.H1.Handle.I3Middle

variable {M : Type} [TopologicalSpace M] {L : C(I,M)} {G : Set M}

theorem finset_path_control {J : Set I} (W : J → TimedWindow L G) (s : Finset J) :
    ∃ Q : PathControl L G, ∀ z ∈ Q.domain,
      (∃ j ∈ s, (W j).weight z.1 = 1) → Q.read (1,z) = z.2 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨initialControl L G,by simp⟩
  | insert j s _ ih =>
    obtain ⟨Q,hQ⟩ := ih
    refine ⟨extendControl Q (W j),?_⟩
    rintro z hz ⟨k,hk,hw⟩
    rcases Finset.mem_insert.mp hk with rfl | hprev
    · exact extendControl_finishes Q _ hz hw
    · exact extendControl_keeps Q (W j) hz (hQ z hz.1 ⟨k,hprev,hw⟩)

/-- The finite native windows and the single connector assembled from them. -/
structure MiddleWindows (L : C(I,M)) (G : Set M) (J : Set I) where
  window : J → TimedWindow L G
  chosen : Finset J
  cover : ∀ t ∈ J, ∃ j ∈ chosen, (window j).weight t = 1
  control : PathControl L G
  finish : ∀ q ∈ control.domain, q.1 ∈ J → control.read (1,q) = q.2

theorem exists_middle_windows {J : Set I} (hJ : IsCompact J)
    (hlocal : ∀ t ∈ J, ∃ W : ConvexWindow M G, L t ∈ W.region) :
    Nonempty (MiddleWindows L G J) := by
  obtain ⟨W,s,hW⟩ := finite_timed_windows L hJ hlocal
  obtain ⟨Q,hQ⟩ := finset_path_control W s
  exact ⟨⟨W,s,hW,Q,fun q hq ht => hQ q hq (hW q.1 ht)⟩⟩

/-- An actual neighborhood in the compact-open topology, testing the
parametrized connector domain only on the compact modified interval. -/
def MiddleWindows.neighborhood {J : Set I} (D : MiddleWindows L G J) : Set C(I,M) :=
  {f | ∀ t ∈ J, (t,f t) ∈ D.control.domain}

theorem MiddleWindows.original_mem {J : Set I} (D : MiddleWindows L G J) :
    L ∈ D.neighborhood :=
  fun t _ => D.control.graph_mem t

theorem MiddleWindows.neighborhood_open {J : Set I} (D : MiddleWindows L G J)
    (hJ : IsCompact J) : IsOpen D.neighborhood := by
  have hc : Continuous (fun z : C(I,M) × I => (z.2,z.1 z.2)) :=
    continuous_snd.prodMk continuous_eval
  apply isOpen_iff_mem_nhds.mpr
  intro f hf
  exact hJ.eventually_forall_of_forall_eventually (fun t ht =>
    (D.control.open_domain.preimage hc).mem_nhds (hf t ht))

theorem middle_closed_seams [T2Space M] (f g : C(I,M)) {a b : I}
    (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) (he : EqOn f g (Icc a b)ᶜ) :
    EqOn f g (Ioo a b)ᶜ := by
  let E : Set I := {t | f t = g t}
  have hE : IsClosed E := isClosed_eq f.continuous g.continuous
  have hEa : Iio a ⊆ E := fun _ ht => he (fun h => (not_le_of_gt ht) h.1)
  have hEb : Ioi b ⊆ E := fun _ ht => he (fun h => (not_le_of_gt ht) h.2)
  have haE : a ∈ E := closure_minimal hEa hE (by
    rw [closure_Iio' (show (Iio a : Set I).Nonempty from ⟨0,ha⟩)]
    exact mem_Iic.mpr (le_refl a))
  have hbE : b ∈ E := closure_minimal hEb hE (by
    rw [closure_Ioi' (show (Ioi b : Set I).Nonempty from ⟨1,hb⟩)]
    exact mem_Ici.mpr (le_refl b))
  intro t ht
  by_cases hc : t ∈ Icc a b
  · by_cases h : t = a
    · subst t
      exact haE
    have hlt : a < t := lt_of_le_of_ne hc.1 (Ne.symm h)
    have hbt : b ≤ t := le_of_not_gt (fun h => ht ⟨hlt,h⟩)
    have hb' : t = b := le_antisymm hc.2 hbt
    subst t
    exact hbE
  · exact he hc

theorem MiddleWindows.relative_homotopy [T2Space M] {p q : M} (L L' : Path p q)
    {a b : I} (ha : 0 < a) (hab : a ≤ b) (hb : b < 1)
    (D : MiddleWindows L.toContinuousMap G (Icc a b))
    (hclose : L'.toContinuousMap ∈ D.neighborhood)
    (heq : EqOn L' L (Icc a b)ᶜ) :
    ∃ H : L.Homotopy L',
      (∀ u t, t ∉ Ioo a b → H (u,t) = L t) ∧
      (∀ u t, L t ∈ G → H (u,t) ∈ G) := by
  have hseam : EqOn L' L (Ioo a b)ᶜ :=
    middle_closed_seams L'.toContinuousMap L.toContinuousMap ha hab hb heq
  have hdom (t : I) : (t,L' t) ∈ D.control.domain := by
    by_cases ht : t ∈ Icc a b
    · exact hclose t ht
    rw [heq ht]
    exact D.control.graph_mem t
  let f : I × I → I × (I × M) := fun z => (z.1,z.2,L' z.2)
  have hc : Continuous f := continuous_fst.prodMk
    (continuous_snd.prodMk (L'.continuous.comp continuous_snd))
  have hF : Continuous (D.control.read ∘ f) := by
    rw [← continuousOn_univ]
    exact D.control.continuous_read.comp hc.continuousOn (fun z _ => hdom z.2)
  have hfix (u t : I) (he : L' t = L t) : D.control.read (f (u,t)) = L t := by
    change D.control.read (u,t,L' t) = L t
    rw [he]
    exact D.control.diag u t
  let H : L.Homotopy L' :=
    { toFun := D.control.read ∘ f
      continuous_toFun := hF
      map_zero_left := fun t => D.control.zero (t,L' t) (hdom t)
      map_one_left := fun t => by
        by_cases ht : t ∈ Icc a b
        · exact D.finish (t,L' t) (hdom t) ht
        · exact (hfix 1 t (heq ht)).trans (heq ht).symm
      prop' := by
        intro u t ht
        rcases ht with h0 | h1
        · subst t
          exact hfix u 0 (L'.source.trans L.source.symm)
        · have he : t = 1 := h1
          subst t
          exact hfix u 1 (L'.target.trans L.target.symm) }
  exact ⟨H,fun u t ht => hfix u t (hseam ht),
    fun u t ht => D.control.read_mem u (t,L' t) (hdom t) ht⟩

end Poincare4D.H1.Handle.I3Middle
