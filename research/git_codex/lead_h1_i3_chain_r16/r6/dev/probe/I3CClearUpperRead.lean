import I3CProjectionMotion
import I3CClearTipWindows
import I5XCircleAvoidTrack

noncomputable section
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle.I3C
open I3UpperSide
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport DifferentialGeometry.Manifold
open DifferentialGeometry.Topology.IndexOnePartner
open I3Middle I3StrictLower I3SmoothMiddle I3NativePeriodic I3UpperSideAux
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {s : Side} {p q : W U}
  {R : OriginalRealization U} {m b : ℕ} {X : Set (W U)}
  {N : NeatFrontier U X} {L A : Path p q} {AP : Presentation X}


variable (F : AnchoredCollarBatch R m b N AP) (T : PreparedTipPair R m b N s L A)

theorem upper_horizontal_avoid (D : MiddleWindows (upperSidePath T).toContinuousMap
    (sideBand R m b s) (Icc T.a T.d))
    (g : ℝ → sideBase U s) (hg : ContMDiff 𝓘(ℝ) sideModel ∞ g) (hp : Periodic g 1)
    (hread : ∀ t ∈ Icc T.a T.d, (t,g (T.sampleTime t)) ∈ D.control.domain)
    (hclear : ∀ θ ∈ upperEnvelope T, (g θ).val ∉ F.projectedBoundaries) :
    ∃ g₁ : ℝ → sideBase U s, ContMDiff 𝓘(ℝ) sideModel ∞ g₁ ∧ Periodic g₁ 1 ∧
      EqOn g₁ g (upperEnvelope T) ∧
      (∀ t ∈ Icc T.a T.d, (t,g₁ (T.sampleTime t)) ∈ D.control.domain) ∧
      ∀ t : unitInterval, (g₁ (T.sampleTime t)).val ∉ F.projectedBoundaries := by
  let π (θ : ℝ) := (g θ).val
  have hπ : ContMDiff 𝓘(ℝ) boundaryBaseModel ∞ π := by
    have hv : ContMDiff sideModel nativeModel ∞ (sideIn U s) := sideIn_model_smooth U s
    have h := boundary_base_projection_smooth.comp (hv.comp hg)
    convert h using 1
    funext t
    exact (sideIn_base U s (g t)).symm
  have hpπ : Periodic π 1 := fun t => congrArg Subtype.val (hp t)
  have hC : IsCompact (range π) := by
    rw [← hpπ.image_Icc (by norm_num : (0:ℝ) < 1) 0,zero_add]
    exact isCompact_Icc.image hπ.continuous
  obtain ⟨O,hO,hOdiag,hOcontrol⟩ :=
    I5X.restrict_compact_diagonal (K := range π) (V := (sideBase U s : Set P))
      hC (sideBase U s).isOpen (by rintro _ ⟨t,rfl⟩; exact (g t).property)
      isOpen_univ (fun _ => mem_univ _)
  let J := Icc T.a T.d
  let _ : CompactSpace J := isCompact_iff_compactSpace.mp isCompact_Icc
  let phase (t : J) := T.sampleTime t.val.val
  have hPhase : Continuous phase :=
    T.sampleTime_continuous.comp (continuous_subtype_val.comp continuous_subtype_val)
  let E : Set (J × sideBase U s) :=
    (fun z => (z.1.val,z.2)) ⁻¹' D.control.domain
  have hE : IsOpen E := D.control.open_domain.preimage
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  let proj : J × sideBase U s → J × P := Prod.map id Subtype.val
  have hProj : IsOpenMap proj :=
    IsOpenMap.id.prodMap (sideBase U s).isOpenEmbedding'.isOpenMap
  obtain ⟨Q,hQ,hQdiag,hQcontrol⟩ := compact_read_diagonal (hπ.continuous.comp hPhase)
    (hProj E hE) (fun t => ⟨(t,g (phase t)),hread _ t.property,rfl⟩)
  let S := range (fun t : unitInterval => T.sampleTime t.val)
  have hS : IsCompact S := isCompact_range
    (T.sampleTime_continuous.comp continuous_subtype_val)
  obtain ⟨b,hb,hbp,hbnear,hbfix,hbclear⟩ := F.avoid_projected_periodic_arc hπ hpπ
    (S := S) (V := (upperEnvelope T)ᶜ) hS (upperEnvelope_closed T).isOpen_compl
    (fun t => not_congr (periodicWindow_periodic _ t))
    (fun θ _ hn => hclear θ (by simpa using hn))
    (hO.inter hQ) (fun x => ⟨hOdiag x,hQdiag x⟩)
  let g₁ (t : ℝ) : sideBase U s :=
    ⟨b t,(hOcontrol (π t) (b t) ⟨t,rfl⟩ (hbnear t).1).1⟩
  have hG : ContMDiff 𝓘(ℝ) sideModel ∞ g₁ := by
    intro t
    have h := hb.contMDiffAt (x := t)
    rw [contMDiffAt_iff_target] at h ⊢
    exact ⟨IsInducing.subtypeVal.tendsto_nhds_iff.mpr h.1,h.2⟩
  refine ⟨g₁,hG,fun t => Subtype.ext (hbp t),?_,?_,?_⟩
  · intro θ hθ
    exact Subtype.ext (hbfix (show θ ∈ (upperEnvelope T)ᶜᶜ by simpa using hθ))
  · intro t ht
    obtain ⟨⟨u,v⟩,hUV,he⟩ := hQcontrol ⟨t,ht⟩ _ (hbnear (T.sampleTime t)).2
    have hu : u = ⟨t,ht⟩ := congrArg Prod.fst he
    have hv : v = g₁ (T.sampleTime t) := Subtype.ext (congrArg Prod.snd he)
    subst u
    subst v
    exact hUV
  · intro t
    exact hbclear _ ⟨t,rfl⟩
theorem upper_clear_embedded_read
    (hL : T.leftSupport ⊆ (haPi U ⁻¹' F.projectedBoundaries)ᶜ)
    (hR : T.rightSupport ⊆ (haPi U ⁻¹' F.projectedBoundaries)ᶜ)
    (D : MiddleWindows (upperSidePath T).toContinuousMap (sideBand R m b s) (Icc T.a T.d)) :
    ∃ g : ℝ → sideBase U s, ContMDiff 𝓘(ℝ) sideModel ∞ g ∧ Periodic g 1 ∧
      EqOn g (upperCurve T) (upperFixed T) ∧
      (∀ θ, mfderiv 𝓘(ℝ) sideModel g θ 1 ≠ 0) ∧
      (∀ θ θ', g θ = g θ' → ∃ k : ℤ, θ' = θ+k) ∧
      (∀ t ∈ Icc T.a T.d, (t,g (T.sampleTime t)) ∈ D.control.domain) ∧
      ∀ t : unitInterval, (g (T.sampleTime t)).val ∉ F.projectedBoundaries := by
  let read : C(I,sideBase U s) :=
    ⟨fun t => upperCurve T (T.sampleTime t),
      (upperCurve_continuous T).comp (T.sampleTime_continuous.comp continuous_subtype_val)⟩
  obtain ⟨O,hO,hdiag,hcontrol⟩ :=
    open_diagonal_for_read isClosed_Icc D read (fun t _ => actual_upper_graph T D t)
  obtain ⟨g,hg,hp,he,hclose⟩ :=
    exists_smooth_loop_approx (upperCurve_continuous T) (upperCurve_periodic T) (upperWide_open T)
      (periodicWindow_periodic _) (upperCurve_smooth T) (upperEnvelope_closed T)
      (periodicWindow_periodic _) (upperEnvelope_subset_wide T) hO hdiag
  have hread (t : I) (ht : t ∈ Icc T.a T.d) :
      (t,g (T.sampleTime t)) ∈ D.control.domain :=
    hcontrol t ht _ (hclose (T.sampleTime t))
  have hClearEnv (θ : ℝ) (hθ : θ ∈ upperEnvelope T) :
      (g θ).val ∉ F.projectedBoundaries := by
    rw [he θ hθ,← sideIn_base U s (upperCurve T θ)]
    exact upper_envelope_avoids hL hR θ hθ
  obtain ⟨g₁,hg₁,hp₁,he₁,hread₁,hclear₁⟩ := upper_horizontal_avoid F T D g hg hp hread hClearEnv
  have hEnv : EqOn g₁ (upperCurve T) (upperEnvelope T) := fun _ h => (he₁ h).trans (he _ h)
  have hsub := (upperSlice_subset_envelope T).trans (upperEnvelope_subset_wide T)
  have hr (θ : ℝ) (ht : θ ∈ upperSlice T) : mfderiv 𝓘(ℝ) sideModel g₁ θ 1 ≠ 0 := by
    have hEq : g₁ =ᶠ[𝓝 θ] upperCurve T := by
      filter_upwards [(upperSlice_open T).mem_nhds ht] with u hu
      exact hEnv (upperSlice_subset_envelope T hu)
    rw [hEq.mfderiv_eq]
    exact upperCurve_regular T (hsub ht)
  have hi (θ θ' : ℝ) (hθ : θ ∈ upperSlice T) (hθ' : θ' ∈ upperSlice T) (e : g₁ θ = g₁ θ') :
      ∃ k : ℤ, θ' = θ+k :=
    upperCurve_protected_inj T θ θ' (hsub hθ) (hsub hθ')
      ((hEnv (upperSlice_subset_envelope T hθ)).symm.trans
      (e.trans (hEnv (upperSlice_subset_envelope T hθ'))))
  let current : C(I,sideBase U s) :=
    ⟨fun t => g₁ (T.sampleTime t),hg₁.continuous.comp (T.sampleTime_continuous.comp continuous_subtype_val)⟩
  obtain ⟨Q,hQ,hQdiag,hQcontrol⟩ := open_diagonal_for_read isClosed_Icc D current hread₁
  let C := range (fun t : unitInterval => g₁ (T.sampleTime t))
  have hC : IsCompact C := isCompact_range
    (hg₁.continuous.comp (T.sampleTime_continuous.comp continuous_subtype_val))
  have hZ : IsClosed ((Subtype.val : sideBase U s → P) ⁻¹' F.projectedBoundaries) :=
    F.projectedBoundaries_compact.isClosed.preimage continuous_subtype_val
  have hDis : Disjoint C ((Subtype.val : sideBase U s → P) ⁻¹' F.projectedBoundaries) := by
    rw [disjoint_left]
    rintro _ ⟨t,rfl⟩
    exact hclear₁ t
  obtain ⟨Q',hQ',hQ'diag,hQ'clear⟩ := compact_clear_diagonal hC hZ hDis
  obtain ⟨g',hg',hp',he',hr',hi',hnear⟩ :=
    I3UpperSide.embed_native_loop_in_diagonal (hQ.inter hQ') (fun x => ⟨hQdiag x,hQ'diag x⟩) (upperSlice_open T) (periodicWindow_periodic _)
      (upperFixed_closed T) (periodicWindow_periodic _) (upperFixed_subset_slice T) hg₁ hp₁ hr hi
  exact ⟨g',hg',hp',fun θ h => (he' h).trans
    (hEnv (upperSlice_subset_envelope T (upperFixed_subset_slice T h))),hr',hi',
    fun t ht => hQcontrol t ht _ (hnear (T.sampleTime t)).1,
    fun t => hQ'clear _ _ ⟨t,rfl⟩ (hnear (T.sampleTime t)).2⟩

end Poincare4D.H1.Handle.I3C
