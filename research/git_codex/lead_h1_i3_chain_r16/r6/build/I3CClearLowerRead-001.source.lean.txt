import I3CPhysicalRebase
import I3CClearTipWindows

noncomputable section
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle.I3C
open I3SmoothMiddle I3SmoothMiddle.FullLowerWindows
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport DifferentialGeometry.Manifold
open DifferentialGeometry.Topology.IndexOnePartner
open I3Middle I3StrictLower I3NativePeriodic I3AuxiliaryModel
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
  {R : OriginalRealization U} {m b : ℕ} {X : Set (W U)} {N : NeatFrontier U X}
  {s : Side} {p q : W U} {L A : Path p q}
  {T : PreparedTipPair R m b N s L A} {D : EmbeddedLowerMiddle T}
  {AP : Presentation X}


variable (F : AnchoredCollarBatch R m b N AP) (B : FullLowerWindows D)

theorem lower_horizontal_avoid (g : ℝ → PhysicalInterior U) :
    let _ := physicalAtlas U
    ContMDiff 𝓘(ℝ) physicalModel ∞ g → Periodic g 1 →
    (∀ t ∈ Icc T.a T.d, (t,(g (T.sampleTime t)).val) ∈ B.targetGraph) →
    (∀ θ ∈ B.envelope, haPi U (g θ).val ∉ F.projectedBoundaries) →
    ∃ g₁ : ℝ → PhysicalInterior U, ContMDiff 𝓘(ℝ) physicalModel ∞ g₁ ∧
      Periodic g₁ 1 ∧ EqOn g₁ g B.envelope ∧
      (∀ t ∈ Icc T.a T.d, (t,(g₁ (T.sampleTime t)).val) ∈ B.targetGraph) ∧
      ∀ t ∈ Icc T.a T.d, haPi U (g₁ (T.sampleTime t)).val ∉ F.projectedBoundaries := by
  let _ := physicalAtlas U
  change ContMDiff 𝓘(ℝ) physicalModel ∞ g → _
  intro hg hp hread hclear
  let J := Icc T.a T.d
  let _ : CompactSpace J := isCompact_iff_compactSpace.mp isCompact_Icc
  let phase (t : J) := T.sampleTime t.val.val
  have hPhase : Continuous phase :=
    T.sampleTime_continuous.comp (continuous_subtype_val.comp continuous_subtype_val)
  let π (t : ℝ) := haPi U (g t).val
  have hπ : ContMDiff 𝓘(ℝ) boundaryBaseModel ∞ π :=
    boundary_base_projection_smooth.comp ((physicalInterior_val_smooth U).comp hg)
  let read (z : J × P) := (z.1.val, (rebasePhysical (z.2,g (phase z.1))).val)
  have hRead : Continuous read := by
    refine (continuous_subtype_val.comp continuous_fst).prodMk ?_
    exact continuous_subtype_val.comp (rebasePhysical_continuous.comp
      (continuous_snd.prodMk (hg.continuous.comp (hPhase.comp continuous_fst))))
  obtain ⟨O,hO,hDiag,hnear⟩ := compact_read_diagonal (hπ.continuous.comp hPhase)
    (B.targetGraph_open.preimage hRead) (by
      intro t
      change (t.val,(rebasePhysical (π (phase t),g (phase t))).val) ∈ B.targetGraph
      rw [show π (phase t) = haPi U (g (phase t)).val from rfl,rebasePhysical_identity]
      exact hread _ t.property)
  let S := range phase
  have hS : IsCompact S := isCompact_range hPhase
  obtain ⟨b,hb,hbp,hbnear,hbfix,hbclear⟩ := F.avoid_projected_periodic_arc hπ
    (fun t => congrArg (fun w : PhysicalInterior U => haPi U w.val) (hp t))
    (S := S) (V := B.envelopeᶜ) hS B.envelope_closed.isOpen_compl
    (fun t => not_congr (periodicWindow_periodic _ t))
    (fun θ _ hn => hclear θ (by simpa using hn)) hO hDiag
  let g₁ (t : ℝ) := rebasePhysical (b t,g t)
  refine ⟨g₁,rebasePhysical_curve_smooth hg hb,fun t => by change rebasePhysical (b (t+1),g (t+1)) = _; rw [hbp t,hp t],?_,?_,?_⟩
  · intro θ hθ
    change rebasePhysical (b θ,g θ) = g θ
    rw [hbfix (show θ ∈ (B.envelopeᶜ)ᶜ by simpa using hθ)]
    exact rebasePhysical_identity _
  · intro t ht
    exact hnear ⟨t,ht⟩ (b (T.sampleTime t)) (hbnear (T.sampleTime t))
  · intro t ht
    exact hbclear _ ⟨⟨t,ht⟩,rfl⟩
/-- Each approximation is controlled by the same open graph, with its
diagonal centered on the current actual read. -/
theorem exists_clear_embedded_lower_read
    (hClear : ∀ t ∈ enlargedTipParameters T B.β, haPi U (D.lower t) ∉ F.projectedBoundaries) :
    let _ := physicalAtlas U
    ∃ g : ℝ → PhysicalInterior U, ContMDiff 𝓘(ℝ) physicalModel ∞ g ∧ Periodic g 1 ∧
      EqOn g B.doubledCurve B.fixed ∧
      (∀ θ, mfderiv 𝓘(ℝ) physicalModel g θ 1 ≠ 0) ∧
      (∀ θ θ', g θ = g θ' → ∃ k : ℤ, θ' = θ+k) ∧
      (∀ t ∈ Icc T.a T.d, (t,(g (T.sampleTime t)).val) ∈ B.targetGraph) ∧
      ∀ t ∈ Icc T.a T.d, haPi U (g (T.sampleTime t)).val ∉ F.projectedBoundaries := by
  let _ := physicalAtlas U
  let _ : IsManifold physicalModel ∞ (PhysicalInterior U) := physicalInterior_manifold U
  obtain ⟨O,hO,hdiag,hcontrol⟩ := B.graph_diagonal B.doubledCurve
    B.doubledCurve_continuous (fun _ ht => B.enlarged_actual_graph ht)
  obtain ⟨g,hg,hp,he,hclose⟩ :=
    exists_smooth_loop_approx B.doubledCurve_continuous B.doubledCurve_periodic B.wide_open
      (periodicWindow_periodic _) B.doubledCurve_smooth B.envelope_closed
      (periodicWindow_periodic _) B.envelope_subset_wide hO hdiag
  have hread (t : I) (ht : t ∈ Icc T.a T.d) :
      (t,(g (T.sampleTime t)).val) ∈ B.targetGraph :=
    hcontrol t ht _ (hclose (T.sampleTime t))
  have hClearEnv (θ : ℝ) (hθ : θ ∈ B.envelope) :
      haPi U (g θ).val ∉ F.projectedBoundaries := by
    rw [he θ hθ]
    exact doubled_lower_envelope_avoids (Z := haPi U ⁻¹' F.projectedBoundaries) B hClear θ hθ
  obtain ⟨g₁,hg₁,hp₁,he₁,hread₁,hclear₁⟩ := lower_horizontal_avoid F B g hg hp hread hClearEnv
  have hEnv : EqOn g₁ B.doubledCurve B.envelope := fun _ h => (he₁ h).trans (he _ h)
  have hsub := B.slice_subset_envelope.trans B.envelope_subset_wide
  have hr (θ : ℝ) (ht : θ ∈ B.slice) : mfderiv 𝓘(ℝ) physicalModel g₁ θ 1 ≠ 0 := by
    have hEq : g₁ =ᶠ[𝓝 θ] B.doubledCurve := by
      filter_upwards [B.slice_open.mem_nhds ht] with u hu
      exact hEnv (B.slice_subset_envelope hu)
    rw [hEq.mfderiv_eq]
    exact B.doubledCurve_regular θ (hsub ht)
  have hi (θ θ' : ℝ) (hθ : θ ∈ B.slice) (hθ' : θ' ∈ B.slice) (e : g₁ θ = g₁ θ') :
      ∃ k : ℤ, θ' = θ+k :=
    B.doubledCurve_inj θ θ' (hsub hθ) (hsub hθ') ((hEnv (B.slice_subset_envelope hθ)).symm.trans
      (e.trans (hEnv (B.slice_subset_envelope hθ'))))
  obtain ⟨Q,hQ,hQdiag,hQcontrol⟩ := B.graph_diagonal g₁ hg₁.continuous hread₁
  let π (x : PhysicalInterior U) := haPi U x.val
  let C := (fun t : unitInterval => g₁ (T.sampleTime t)) '' Icc T.a T.d
  have hC : IsCompact C := isCompact_Icc.image
    (hg₁.continuous.comp (T.sampleTime_continuous.comp continuous_subtype_val))
  have hZ : IsClosed (π ⁻¹' F.projectedBoundaries) :=
    F.projectedBoundaries_compact.isClosed.preimage
      (boundary_base_projection_smooth.continuous.comp continuous_subtype_val)
  have hDis : Disjoint C (π ⁻¹' F.projectedBoundaries) := by
    rw [disjoint_left]
    rintro _ ⟨t,ht,rfl⟩
    exact hclear₁ t ht
  obtain ⟨Q',hQ',hQ'diag,hQ'clear⟩ := compact_clear_diagonal hC hZ hDis
  obtain ⟨g',hg',hp',he',hr',hi',hnear⟩ :=
    I3SmoothMiddle.FullLowerWindows.embed_native_loop_in_diagonal (hQ.inter hQ') (fun x => ⟨hQdiag x,hQ'diag x⟩) B.slice_open (periodicWindow_periodic _)
      B.fixed_closed (periodicWindow_periodic _) B.fixed_subset_slice hg₁ hp₁ hr hi
  exact ⟨g',hg',hp',fun θ h => (he' h).trans
      (hEnv (B.slice_subset_envelope (B.fixed_subset_slice h))),hr',hi',
    fun t ht => hQcontrol t ht _ (hnear (T.sampleTime t)).1,
    fun t ht => hQ'clear _ _ ⟨t,ht,rfl⟩ (hnear (T.sampleTime t)).2⟩

end Poincare4D.H1.Handle.I3C
