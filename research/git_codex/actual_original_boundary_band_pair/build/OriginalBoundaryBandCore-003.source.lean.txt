import OriginalBoundaryBandTarget
import OriginalSignedCoordinatesMain
import OriginalStationaryOpenDomainsCore
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff
namespace Poincare4D.ActualOriginalBoundaryBandPair
open ActualNativeStartData ActualNativeRoundPositionProducer ActualRoundMixedTransport
open ActualNativeDualClearingNext
open ManifoldArcRealization.FiniteFamilyDiskClearing
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open ManifoldRelativeImmersion ActualImmersionSelfPairs SameRichCollarGenericDisk
open ActualCollarImmersionBridge NormalTubeParallelTransversality ActualWhitneyCircle CleanSphereArcs
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

open ActualOriginalSingleDiskClearing
open CoreNormalImmersionAtlas.DifferentialNormalComplement

open ActualClearingNormalDataPushforward ActualClearedBoundaryImageGerm

open ActualSameClearingNormalBoundary ActualNativeWholeBoundaryChart ActualRoundLensImageTransport

open ActualOriginalClearedBoundaryChart ActualClearedStationaryOpenGerm
open ActualHalfDiskInteriorFrontier ActualHalfDiskLensCoordinates ActualHalfDiskSmoothDomainExtension
open CleanArcRealization WhitneyBoundaryRealization

/-- The old clearing package's fixed source chart already has the original
left clock: its full source germ and original sphere injection determine it.
No fresh chart is selected to obtain a preferred orientation. -/
theorem recover_original_left_clock
    {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    {r s : ℝ} {O : Opens X}
    {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O}
    {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q}
    {a : NormalBall r} {b : NormalBall s}
    {A : TubeArcData O T Q S a b} {γL γR : ℝ → CellBoundary 3}
    {E : OpenTwoMatchedEdges O T Q S a b A γL γR}
    {W : OpenWholeCollar O T Q S a b E}
    {F : C(Lens,X)} {N : Set WholeWhitneyCollar.Plane}
    (B : ProtectedGenericDisk W.collar F N)
    (c : PartialDiffeomorph sphereComplexModel IPlane (CellBoundary 3) ℂ ∞)
    (cleared : C(CellBoundary 3,X))
    (hshared : ∀ t ∈ Icc (-1:ℝ) 1,
      cleared (c.symm (t:ℂ)) = globalHalfDiskMap B.beta (UpperArc.circle t))
    (hgerm : ∀ t ∈ Icc (-1:ℝ) 1,
      cleared =ᶠ[𝓝 (c.symm (t:ℂ))] originalSphereMap O T a) :
    ∀ t ∈ Icc (-1:ℝ) 1, c.symm (t:ℂ) = γL ((t+1)/2) := by
  intro t ht
  apply (normalSlice_closedEmbedding O T a).injective
  change originalSphereMap O T a (c.symm (t:ℂ)) = originalSphereMap O T a (γL ((t+1)/2))
  have hu : (t+1)/2 ∈ Icc (0:ℝ) 1 := by constructor <;> linarith [ht.1,ht.2]
  calc
    originalSphereMap O T a (c.symm (t:ℂ)) = cleared (c.symm (t:ℂ)) :=
      (hgerm t ht).eq_of_nhds.symm
    _ = globalHalfDiskMap B.beta (UpperArc.circle t) := hshared t ht
    _ = B.beta (planeCoordinates.symm (diam ((t+1)/2))) :=
      ActualOriginalStationaryOpenDomains.original_circle_formula B.beta t ht
    _ = A.arcs.leftExtension ((t+1)/2) := B.left ⟨(t+1)/2,hu⟩
    _ = originalSphereMap O T a (γL ((t+1)/2)) := (E.edges.F.left_arc _).symm

/-- The full original clearing witnesses supply the coordinate domains,
both clean boundary triples and the actual signed corner product. One source
reflection then gives the two full corner germs of the local circular pair. -/
theorem originalBoundaryBandPairTarget_holds : originalBoundaryBandPairTarget := by
  intro X _ _ _ _ r s O T Q S a b A gammaL gammaR E W F N B hrich f g hf hg harc hindex
  obtain ⟨V,Bnew,hV,hfront,hVK,hVKnew,hEq,hrep,hpos,hleft,hright,
    α,hc,hs,he,ha,hδ,hefin,hδs,hregular,hhits,havoid,hposition,hq,hqe,
    cleared,hclear,hhom,hfixed,hagree,hreg,hnormal,hlens,Φ,hchart,
    hclosed,hsmooth,hrank,hhalf,hfrontfib,hfrontgerm,
    c,J,hJ,hIJ,htarg,hshared,hfib,hmove,hclean⟩ :=
    ActualOriginalAdaptedStationaryAssembly.originalCleanColumnsPackage
      X r s O T Q S a b A gammaL gammaR E W F N B hrich f g hf hg harc
  obtain ⟨Vboundary,hVboundary,hδboundary,hBboundary,hboundaryfib,hboundaryrange,
    hΦsource,hΦzero,U,hU,hΓU,ρ,hρ,hroom,hmaps,hUzero,hroomfib,hroomrange⟩ := hchart
  have hclock := recover_original_left_clock Bnew c cleared
    (fun t ht => hshared t (hIJ ht)) (fun t ht => (hfib t ht).2.2)
  obtain ⟨cM,JM,UM,hJM,hIM,hMtarg,hMclock,hMforward,hMshared,
    hUM,hUMreal,hUMtarget,hMsmooth,hMmaps,hMvariation,hMclean⟩ :=
    ActualOriginalMovingCleanColumns.originalMovingCleanColumnsTarget_holds
      X r s O T Q S a b A gammaL gammaR E W F N Bnew Φ hrich hΦsource hΦzero
  have hct : ∀ t ∈ Icc (-1:ℝ) 1, (t:ℂ) ∈ c.target ∧
      c.symm (t:ℂ) = gammaL ((t+1)/2) :=
    fun t ht => ⟨htarg t (hIJ ht),hclock t ht⟩
  have hcMt : ∀ t ∈ Icc (-1:ℝ) 1, (t:ℂ) ∈ cM.target ∧
      cM.symm (t:ℂ) = gammaR ((t+1)/2) :=
    fun t ht => ⟨hMtarg t (hIM ht),hMclock t⟩
  obtain ⟨Uδ,Uχ,Uσ,hUδ,hUχ,hUσ,hδreal,hδcircle,hχreal,hσreal,
    hδsmooth,hχsmooth,hσsmooth,hχsource,hσsource,hδtarget,hχtarget,hσtarget⟩ :=
    ActualOriginalThreeCoordinateDomains.originalThreeCoordinateDomainsTarget_holds
      X r s O T Q S a b A gammaL gammaR E W F N Bnew Φ c cM cleared
      hΦsource hΦzero hct hcMt (fun t ht => (hfib t ht).2.2)
  let δc := Φ.symm ∘ globalHalfDiskMap Bnew.beta
  let χc := Φ.symm ∘ originalSphereMap Q S b ∘ cM.symm
  let σc := Φ.symm ∘ cleared ∘ c.symm
  have hSclean (t : ℝ) (ht : t ∈ Icc (-1:ℝ) 1) :
      LinearIndependent ℝ (boundaryColumns (δc ∘ UpperArc.radial) σc t) := by
    have hx : (globalHalfDiskMap Bnew.beta ∘ UpperArc.radial) (t:ℂ) ∈ Φ.target := by
      simpa only [Function.comp_apply,UpperArc.radial_real] using
        hδtarget (hδcircle ⟨t,ht,rfl⟩)
    have hdf : ContMDiffAt IPlane JFour ∞
        (globalHalfDiskMap Bnew.beta ∘ UpperArc.radial) (t:ℂ) :=
      (globalHalfDiskMap_smooth Bnew.smooth).contMDiffAt.comp (t:ℂ)
        UpperArc.contDiff_radial.contMDiff.contMDiffAt
    have hsg := ActualClearedSourceChartTangent.clearedSourceChartTangentTarget_holds
      X r O T a c cleared (t:ℂ) (htarg t (hIJ ht)) (hfib t ht).2.2
    have heq : (globalHalfDiskMap Bnew.beta ∘ UpperArc.radial) (t:ℂ) =
        (cleared ∘ c.symm) (t:ℂ) := by
      simpa only [Function.comp_apply,UpperArc.radial_real] using (hshared t (hIJ ht)).symm
    exact ActualNativeColumnChartTransport.nativeColumnChartTransportTarget_holds
      X Φ (globalHalfDiskMap Bnew.beta ∘ UpperArc.radial) (cleared ∘ c.symm)
      t hx hdf hsg.1 heq (hclean t ht)
  have hproduct := ActualOriginalSignedCornerCoordinates.originalSignedCornerCoordinateTarget_holds
    X r s O T Q S a b A gammaL gammaR E W F N Bnew Φ c cM cleared
    hΦsource hΦzero hct hcMt (fun t ht => (hfib t ht).2.2) hindex
  have hproduct' : 0 < volumeCovector (boundaryColumns δc χc (-1))
      (fderiv ℝ σc (-1:ℂ) Complex.I) *
      volumeCovector (boundaryColumns δc χc 1) (fderiv ℝ σc (1:ℂ) Complex.I) := by
    simpa only [ActualOriginalCornerCompatibilityNext.cornerEndpointVolume,
      Complex.ofReal_neg, Complex.ofReal_one] using hproduct
  obtain ⟨R,hR,hRreal,hUR,hRaxis,hRsmooth,hRclean,hpm,hpp⟩ :=
    ActualMovingCornerSignNormalization.movingCornerSignNormalization
      δc χc σc Uχ hUχ (fun t ht => hχreal ⟨t,ht,rfl⟩) hχsmooth hproduct'
  have hcleanM (t : ℝ) (ht : t ∈ Icc (-1:ℝ) 1) :
      LinearIndependent ℝ (boundaryColumns δc (χc ∘ R) t) := hRclean t ht (hMclean t ht)
  have hpair := ActualLocalCircularBandPair.localCircularBandPairTarget_holds
    δc (χc ∘ R) σc Uδ (R ⁻¹' Uχ) Uσ hUδ hUR hUσ
    (fun t ht => ⟨hδreal ⟨t,ht,rfl⟩,hδcircle ⟨t,ht,rfl⟩⟩)
    hRaxis (fun t ht => hσreal ⟨t,ht,rfl⟩) hδsmooth hRsmooth hσsmooth
    hcleanM hSclean hpm hpp
  exact ⟨V,Bnew,hV,hfront,hVK,hVKnew,hEq,hrep,hpos,hleft,hright,
    α,hc,hs,he,ha,hδ,hefin,hδs,hregular,hhits,havoid,hposition,hq,hqe,
    cleared,hclear,hhom,hfixed,hagree,hreg,hnormal,hlens,Φ,
    ⟨Vboundary,hVboundary,hδboundary,hBboundary,hboundaryfib,hboundaryrange,
      hΦsource,hΦzero,U,hU,hΓU,ρ,hρ,hroom,hmaps,hUzero,hroomfib,hroomrange⟩,
    hclosed,hsmooth,hrank,hhalf,hfrontfib,hfrontgerm,
    c,J,hJ,hIJ,htarg,hshared,hfib,hmove,hclean,hclock,cM,hcMt,
    R,hR,hRreal,hcleanM,hpm,hpp,hpair⟩

end Poincare4D.ActualOriginalBoundaryBandPair

#print axioms Poincare4D.ActualOriginalBoundaryBandPair.originalBoundaryBandPairTarget_holds

