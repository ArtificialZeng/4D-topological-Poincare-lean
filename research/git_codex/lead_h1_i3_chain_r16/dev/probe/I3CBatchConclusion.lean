import I3CClosedCellPaths
import I3CCoreHomotopy
import I3CStrip
import I3CLoopPresentation

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I3C
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

theorem site_closedTwoCell {X : Set (W U)} {N : NeatFrontier U X}
    (S : HandleSiteR2 X N .attach) (hk : S.k = 2) (hp : S.placement = .interior) :
    ∃ D : ClosedTwoCell X, D.disk = S.disk := by
  have hClose := (interior_two_core_data S hk hp).1.isClosed
  rcases S with ⟨k, h1, h2, p, f, hSmooth, hInj, hRank, hStr, hAtt, hSide, hTrans, hFace⟩
  change k = 2 at hk
  change p = .interior at hp
  subst k
  subst p
  change IsClosed (f '' closedBall 0 1) at hClose
  let g : ClosedTwoDisk → ↥(f '' closedBall 0 1) :=
    fun z => ⟨f z.val, ⟨z.val,z.property,rfl⟩⟩
  have hg : Continuous g :=
    (hSmooth.continuous.comp continuous_subtype_val).subtype_mk _
  have hBij : Bijective g := by
    constructor
    · intro x y h
      apply Subtype.ext
      exact hInj x.property y.property (congrArg Subtype.val h)
    · rintro ⟨w,⟨z,hz,rfl⟩⟩
      exact ⟨⟨z,hz⟩,rfl⟩
  let : CompactSpace ClosedTwoDisk :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Disk 2) 1)
  let e : ClosedTwoDisk ≃ₜ ↥(f '' closedBall 0 1) :=
    hg.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g hBij)
  refine ⟨⟨f '' closedBall 0 1, hClose, e, ?_⟩, rfl⟩
  intro z
  change f z.val ∈ X ↔ ‖z.val‖ = 1
  constructor
  · intro hz
    by_contra hne
    have hs : z.val ∈ coreDom .interior 2 \ attachArc .interior 2 := by
      refine ⟨z.property, ?_⟩
      simpa [attachArc, mem_sphere, dist_zero_right] using hne
    exact (hSide ⟨z.val, hs, rfl⟩) hz
  · intro hn
    apply (neat_isClosed N).frontier_subset
    apply hAtt
    exact ⟨z.val, by simpa [attachArc, mem_sphere, dist_zero_right] using hn, rfl⟩

theorem interiorCorePathLiftLeaf_holds : InteriorCorePathLiftLeaf U := by
  classical
  intro X N j S hDis hS p q γ
  choose D hD using fun i => site_closedTwoCell (S i) (hS i).1 (hS i).2
  have he : ClosedTwoCell.carrier D = coreUnion S := by
    simp only [ClosedTwoCell.carrier, coreUnion, hD]
  have hCellDis : Pairwise (fun i i' => Disjoint (D i).disk (D i').disk) := by
    intro i i' hne
    simpa only [hD] using hDis hne
  let Test (C : Set (W U)) : Prop :=
    ∀ (hsub : X ⊆ C) (γ : Path (inc X C hsub p) (inc X C hsub q)),
      ∃ δ : Path p q, γ.Homotopic (δ.map (inc X C hsub).continuous)
  have hP : Test (ClosedTwoCell.carrier D) :=
    fun _ γ => ClosedTwoCell.old_path_surjective D (neat_isClosed N) hCellDis p q γ
  have hQ : Test (coreUnion S) := he ▸ hP
  exact hQ subset_union_left γ

/-- The literal old-tail inclusion induces a surjection at every old basepoint. -/
theorem interiorTwoCore_piOne_surjective {X : Set (W U)} (N : NeatFrontier U X)
    {j : ℕ} (S : Fin j → HandleSiteR2 X N .attach)
    (hD : Pairwise (fun i i' => Disjoint (S i).disk (S i').disk))
    (hS : ∀ i, (S i).k = 2 ∧ (S i).placement = .interior) (p : X) :
    Surjective (FundamentalGroup.map (inc X (coreUnion S) subset_union_left) p) := by
  let e := inc X (coreUnion S) subset_union_left
  intro a
  obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective a.toPath
  obtain ⟨δ, hδ⟩ := interiorCorePathLiftLeaf_holds X N S hD hS p p γ
  refine ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ), ?_⟩
  change FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (δ.map e.continuous)) =
    FundamentalGroup.fromPath a.toPath
  exact congrArg FundamentalGroup.fromPath
    ((Path.Homotopic.Quotient.eq.mpr hδ).symm.trans hγ)

theorem interiorTwoBatchEffectLeaf_holds : InteriorTwoBatchEffectLeaf U :=
  interiorTwoBatchEffect_of_corePathLift interiorCorePathLiftLeaf_holds

theorem i3GeometryW_of_geometry_leaves (R : OriginalRealization U)
    (hFinite : FinitePresentationLeaf R) (hMarked : MarkedRelativeGeneralPosition U)
    (hInterior : AdmittedInteriorGeneralPosition U) (hRoute : AdmittedExchangeRoutingLeaf R) :
    i3GeometryW R :=
  i3GeometryW_of_remaining_leaves R hFinite hMarked hInterior hRoute interiorTwoBatchEffectLeaf_holds

theorem i3GeometryW_of_loop_and_geometry_leaves (R : OriginalRealization U)
    (hFinite : FiniteLoopPresentationLeaf R) (hMarked : MarkedRelativeGeneralPosition U)
    (hInterior : AdmittedInteriorGeneralPosition U) (hRoute : AdmittedExchangeRoutingLeaf R) :
    i3GeometryW R :=
  i3GeometryW_of_geometry_leaves R (finitePresentation_of_loopPresentation R hFinite)
    hMarked hInterior hRoute

end Poincare4D.H1.Handle.I3C
