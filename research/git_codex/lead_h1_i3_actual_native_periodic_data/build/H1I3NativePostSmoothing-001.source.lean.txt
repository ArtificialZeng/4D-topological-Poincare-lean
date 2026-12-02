import H1I3NativePeriodicClasses

noncomputable section
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle.I3SmoothMiddle.PreparedTipPair
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport DifferentialGeometry.Manifold
open I3Middle I3StrictLower I3NativePeriodic I3SmoothMiddle
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
  {R : OriginalRealization U} {m b : ℕ} {X : Set (W U)} {N : NeatFrontier U X}
  {s : Side} {p q : W U} {L A : Path p q}
  (T : PreparedTipPair R m b N s L A)

def sliceOpen : Set ℝ := periodicWindow
  (Ioo (T.sampleTime (7*T.ε/16)) (T.sampleTime (13*T.ε/16)) ∪
    Ioo (T.sampleTime (1-13*T.ε/16)) (T.sampleTime (1-7*T.ε/16)))

def smoothingEnvelope : Set ℝ := periodicWindow
  (Icc (T.sampleTime (7*T.ε/16)) (T.sampleTime (13*T.ε/16)) ∪
    Icc (T.sampleTime (1-13*T.ε/16)) (T.sampleTime (1-7*T.ε/16)))

theorem sliceOpen_isOpen : IsOpen T.sliceOpen :=
  periodicWindow_open (isOpen_Ioo.union isOpen_Ioo)

theorem sliceOpen_periodic (v : ℝ) : v ∈ T.sliceOpen ↔ v+1 ∈ T.sliceOpen :=
  periodicWindow_periodic _ v

theorem protectedClosed_subset_sliceOpen : T.protectedClosed ⊆ T.sliceOpen := by
  apply periodicWindow_mono
  have hε := T.ε_pos
  intro u hu
  rcases hu with hu | hu
  · exact Or.inl ⟨(T.sampleTime_mono (by linarith)).trans_le hu.1,
      hu.2.trans_lt (T.sampleTime_mono (by linarith))⟩
  · exact Or.inr ⟨(T.sampleTime_mono (by linarith)).trans_le hu.1,
      hu.2.trans_lt (T.sampleTime_mono (by linarith))⟩

theorem sliceOpen_subset_envelope : T.sliceOpen ⊆ T.smoothingEnvelope :=
  periodicWindow_mono (union_subset_union Ioo_subset_Icc_self Ioo_subset_Icc_self)

theorem envelope_subset_protectedOpen : T.smoothingEnvelope ⊆ T.protectedOpen := by
  apply periodicWindow_mono
  have hε := T.ε_pos
  intro u hu
  rcases hu with hu | hu
  · exact Or.inl ⟨(T.sampleTime_mono (by linarith)).trans_le hu.1,
      hu.2.trans_lt (T.sampleTime_mono (by linarith))⟩
  · exact Or.inr ⟨(T.sampleTime_mono (by linarith)).trans_le hu.1,
      hu.2.trans_lt (T.sampleTime_mono (by linarith))⟩

/-- Graph control for a continuous new sample whose graph is already in the
actual original window. The diagonal is centered on this new native read. -/
theorem post_smoothing_diagonal (g : ℝ → PhysicalInterior U) (hg : Continuous g)
    (hread : ∀ t ∈ Icc T.a T.d, (t,(g (T.sampleTime t)).val) ∈ T.middle.control.domain) :
    ∃ O : Set (PhysicalInterior U × PhysicalInterior U), IsOpen O ∧ (∀ x, (x,x) ∈ O) ∧
      ∀ t ∈ Icc T.a T.d, ∀ y, (g (T.sampleTime t),y) ∈ O →
        (t,y.val) ∈ T.middle.control.domain := by
  let read : I → PhysicalInterior U := fun t => g (T.sampleTime t)
  have hr : Continuous read := by
    apply hg.comp
    unfold sampleTime
    fun_prop
  let Bad : Set (I × (PhysicalInterior U × PhysicalInterior U)) :=
    {z | z.1 ∈ Icc T.a T.d ∧ read z.1 = z.2.1 ∧ (z.1,z.2.2.val) ∉ T.middle.control.domain}
  have hmem : Continuous (fun z : I × (PhysicalInterior U × PhysicalInterior U) =>
      (z.1,z.2.2.val)) :=
    continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd.snd)
  have hBad : IsClosed Bad :=
    (isClosed_Icc.preimage continuous_fst).inter
      ((isClosed_eq (hr.comp continuous_fst) continuous_snd.fst).inter
        (T.middle.control.open_domain.preimage hmem).isClosed_compl)
  refine ⟨(Prod.snd '' Bad)ᶜ,(isClosedMap_snd_of_compactSpace _ hBad).isOpen_compl,?_,?_⟩
  · intro x hx
    obtain ⟨⟨t,xy⟩,ht,hxy⟩ := hx
    change xy = (x,x) at hxy
    subst xy
    have h : read t = x := ht.2.1
    exact ht.2.2 (h ▸ hread t ht.1)
  · intro t ht y hO
    by_contra h
    exact hO ⟨(t,read t,y),⟨ht,rfl,h⟩,rfl⟩

/-- For the actual periodic curve, reserve an open regular and injective
window after smoothing and retain the native graph condition for the next slice. -/
theorem native_post_smoothing_slice_data :
    let _ := physicalAtlas U
    ∃ g : ℝ → PhysicalInterior U, ContMDiff 𝓘(ℝ) physicalModel ∞ g ∧ Periodic g 1 ∧
      EqOn g T.nativeCurve T.smoothingEnvelope ∧
      (∀ v ∈ T.sliceOpen, mfderiv 𝓘(ℝ) physicalModel g v 1 ≠ 0) ∧
      (∀ u v, u ∈ T.sliceOpen → v ∈ T.sliceOpen → g u = g v → ∃ k : ℤ, v = u+k) ∧
      (∀ t ∈ Icc T.a T.d, (t,(g (T.sampleTime t)).val) ∈ T.middle.control.domain) ∧
      ∃ O : Set (PhysicalInterior U × PhysicalInterior U), IsOpen O ∧ (∀ x, (x,x) ∈ O) ∧
        ∀ t ∈ Icc T.a T.d, ∀ y, (g (T.sampleTime t),y) ∈ O →
          (t,y.val) ∈ T.middle.control.domain := by
  let _ := physicalAtlas U
  let _ : IsManifold physicalModel ∞ (PhysicalInterior U) := physicalInterior_manifold U
  have hP : IsClosed T.smoothingEnvelope :=
    periodicWindow_closed (isCompact_Icc.union isCompact_Icc)
  obtain ⟨g,hg,hp,he,hread⟩ :=
    smooth_loop_read_in_middle_window (IM := physicalModel) isClosed_Icc T.middle Subtype.val
      continuous_subtype_val (fun t => T.sampleTime t) T.nativeCurve_continuous
      T.nativeCurve_periodic T.protectedOpen_isOpen T.protectedOpen_periodic
      T.nativeCurve_protected_smooth hP (periodicWindow_periodic _)
      T.envelope_subset_protectedOpen (fun _ ht => T.nativeCurve_sample ht)
  have hsub := T.sliceOpen_subset_envelope.trans T.envelope_subset_protectedOpen
  refine ⟨g,hg,hp,he,?_,?_,hread,T.post_smoothing_diagonal g hg.continuous hread⟩
  · intro v hv
    have hEq : g =ᶠ[𝓝 v] T.nativeCurve := by
      filter_upwards [T.sliceOpen_isOpen.mem_nhds hv] with u hu
      exact he u (T.sliceOpen_subset_envelope hu)
    rw [hEq.mfderiv_eq]
    exact T.nativeCurve_protected_regular v (hsub hv)
  · intro u v hu hv e
    apply T.nativeCurve_protected_inj u v (hsub hu) (hsub hv)
    exact (he u (T.sliceOpen_subset_envelope hu)).symm.trans
      (e.trans (he v (T.sliceOpen_subset_envelope hv)))

end Poincare4D.H1.Handle.I3SmoothMiddle.PreparedTipPair
