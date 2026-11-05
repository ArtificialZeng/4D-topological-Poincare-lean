import OriginalSignedPhysicalCore
import NativeCoherentFixedGenMain

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualOriginalSignedMatrix
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperCobordism ProperJointHandles AllStrataCommonCut CommonEndCutProducer
open ProperMorseHandleCharts ProperMorseHandleAttachment OriginalSmoothSphereTubes
open ActualJointRoundingContract ActualAllStrataPairPasting ActualJointGlobalRegularFamily
open ActualJointDeepTransport HCAllStrataCriticalValueContract NativeComparisonTransport
open ControlledAllStrataAttachment NativeJointSuspension
open ActualOriginalUpperSelectedRead ActualOriginalSelectedCellCollapse ActualOriginalTwoHandleCollapse
open ActualOriginalCommonDeepPair ActualOriginalTwoCoreRelativeRead ActualOriginalCellularReadNormalization
open ActualConstructedCellLevelTrace ActualOriginalHandleBoundary ActualOriginalThreeCoreBoundaryRadial
open ActualSphereHomologyOutwardComparison ActualOriginalThreeCoreConnecting ActualNativeAttachingGapFlow
open RegularLevelSmoothTransport ActualOriginalSphereIdentification ActualRegularMiddleLevelSmooth
open ActualRegularMiddleLevelBoundary ActualMorseLevelSpheres ActualSmoothMorseNormalProducts
open ActualOriginalNativeThreeBoundary ActualOriginalUpperLevelNormalProduct ActualSameBandReadExtension
open ActualRetainedCocoreFinishHomotopy ActualOriginalSameBandSmallNativeBelt
open CountableMorseSupplier RegularMorseSphereLevels RegularChartFamilyRefinement
open FiniteCommonCriticalAttachments ActualRefinedAdjacentCountBand
open ActualNativeStageInclusionPi1
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
  {U : Opens P} {g : CappedCylinder (U:Set P) → ℝ}
  {f₀ : P → ℝ} {f₁ : U → ℝ} {u v : ℝ}
  {N : Set (CappedCylinder (U:Set P))}


open ActualOriginalAdjacentStageRead

open ActualUniformAdjacentStageWitnesses

open ActualAdjacentRadialReadClass
open ActualUniformNativeThreeRead ActualChosenColevelCoordinates ActualColevelTwoBasis
open ActualAllStrataLocalTwoPair

open ActualUniformChosenColevelCoordinates ActualAdjacentColevelBoundary ActualColevelThreeBasis
variable {c ρ c₂ ρ₂ : ℝ}

open ActualOriginalColevelBoundaryMatrix ActualOriginalNativeReadZero
open OriginalCountableMorseDecomposition ActualOriginalNormalTubeCollapse
open ActualOriginalHomologicalIncidence ManifoldRelativeImmersion NormalTubeParallelTransversality FramedSphereTransport

open ActualOriginalMatrixForwardZero ActualNativeCoherentFixedGen
open ActualRadialReadNormalProduct ActualRadialReadCollapse ActualFixedRoundingRadialComparison
open ActualRegularLevelOrientation ActualNativeTubeIntegralDegree
open ActualWhitneyMeetingEndpointSignComparison


/-- Actual fixed-GEN calibration is selected once per whole row family.
The old matrix VALUE and the produced physical comparison identify integers;
there is no desired signed-entry or zero premise. -/
theorem coherentEntries_of_physical
    (F : JointFamily U g f₀ f₁ u v N) (c₂ c₃ η : ℝ)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (W₂ : StageWitness F c₂ η hg) (W₃ : StageWitness F c₃ η hg)
    (Rband : RegularBand U g (c₂+W₂.A.b/4) (c₃-W₃.A.cut.δ))
    (B : SmoothTransportFamily U g hg (c₂+W₂.A.b/4) (c₃-W₃.A.cut.δ) Rband)
    (hα : c₂+W₂.A.b/4∈Icc (c₂+W₂.A.b/4) (c₃-W₃.A.cut.δ))
    (ht : (c₂+c₃)/2∈Icc (c₂+W₂.A.b/4) (c₃-W₃.A.cut.δ))
    (hOld₂ : ∀i : NativeRows F c₂,
      g i.val.val.val+(handleRadius (indexTwoChart (F.interior.D i.val.val) i.property))^2/2∈
        Icc (c₂+W₂.A.b/4) (c₃-W₃.A.cut.δ))
    (hOld₃ : ∀j : NativeColumns F c₃,
      g j.val.val.val-handleHeight (indexThreeChart (F.interior.D j.val.val) j.property)∈
        Icc (c₂+W₂.A.b/4) (c₃-W₃.A.cut.δ))
    (Rt : ∀_i : NativeRows F c₂,C(FullLevel U g ((c₂+c₃)/2),OnePoint OpenCore))
    (E : NativeRows F c₂→NativeColumns F c₃→ℤ)
    (hvalue : ∀(i : NativeRows F c₂) (j : NativeColumns F c₃),
      integralAbsoluteToRelative 2 targetPoint
        (integralSingularHomologyMap 2
          ((Rt i).comp (originalAttachingFamily
            (indexThreeChart (F.interior.D j.val.val) j.property) (hOld₃ j)
              B ((c₂+c₃)/2) ht)) integralCanonicalSphereClass)=E i j • targetGenerator)
    (hphysical : originalPhysicalFamilyProperty F c₂ c₃ η hg W₂ W₃ Rband B hα ht hOld₂ hOld₃ Rt) :
    let _:=bandLevelChartedSpace Rband hg (c₂+W₂.A.b/4) hα
    let _ : IsManifold JFour ∞ (FullLevel U g (c₂+W₂.A.b/4)) :=
      actualFullLevel_isManifold U g hg (c₂+W₂.A.b/4)
        (bandInteriorRegular Rband _ hα) (bandBottomRegular Rband _ hα) (bandTopRegular Rband _ hα)
    ∃_oα : DifferentialGeometry.ManifoldOrientation JFour (FullLevel U g (c₂+W₂.A.b/4)) 4,
    ∃rowSign : NativeRows F c₂→ℤ,∃columnSign : NativeColumns F c₃→ℤ,
      (∀i,rowSign i=1 ∨ rowSign i= -1) ∧
      (∀j,columnSign j=1 ∨ columnSign j= -1) ∧
      ∀(i : NativeRows F c₂) (j : NativeColumns F c₃),
        nativeEntrySignedProperty F c₂ c₃ hg i.val i.property j.val j.property
          (c₂+W₂.A.b/4) (c₃-W₃.A.cut.δ) Rband (hOld₂ i) (hOld₃ j)
          (c₂+W₂.A.b/4) hα B (E i j) (rowSign i) (columnSign j) := by
  let α:=c₂+W₂.A.b/4
  let t:=(c₂+c₃)/2
  let _:=bandLevelChartedSpace Rband hg α hα
  let _:=bandLevelChartedSpace Rband hg t ht
  let _ : IsManifold JFour ∞ (FullLevel U g α) := actualFullLevel_isManifold U g hg α
    (bandInteriorRegular Rband α hα) (bandBottomRegular Rband α hα) (bandTopRegular Rband α hα)
  let D₃:=fun j : NativeColumns F c₃ => indexThreeChart (F.interior.D j.val.val) j.property
  let Q₃:=fun j : NativeColumns F c₃ =>
    let _:=bandLevelChartedSpace Rband hg (g j.val.val.val-handleHeight (D₃ j)) (hOld₃ j)
    transportedTubeOpen (B.maps _ (hOld₃ j) α hα) (attachingTubeOpen U g (D₃ j))
  let d₃:=fun j : NativeColumns F c₃ =>
    let _:=bandLevelChartedSpace Rband hg (g j.val.val.val-handleHeight (D₃ j)) (hOld₃ j)
    bandAttachingTube (D₃ j) (hOld₃ j) B α hα
  let e₃:=fun j : NativeColumns F c₃ =>
    normalDiskOnePointSphere (handleRadius (D₃ j)) (beltNormalRadius_pos (D₃ j))
  let z₃:=fun j : NativeColumns F c₃ =>
    (⟨0,by simpa using beltNormalRadius_pos (D₃ j)⟩ : NormalBall (handleRadius (D₃ j)))
  let z₁ : NormalBall 1:=⟨0,by norm_num⟩
  obtain ⟨oα,O,T,hclass,hdegree⟩:=hphysical
  let eT:=fun _i : NativeRows F c₂ => normalDiskOnePointSphere 1 (by norm_num)
  obtain ⟨rowUnit,columnUnit,hrow,hcol,hlocal,hrole,hany,hfinsupp,hfixed⟩:=
    actual_native_coherent_fixed_gen (FullLevel U g α) oα
      (NativeRows F c₂) (NativeColumns F c₃) (fun _=>1) (fun j=>handleRadius (D₃ j))
      (fun _=>by norm_num) (fun j=>beltNormalRadius_pos (D₃ j)) O Q₃ T d₃ eT e₃
  let eY:=fun _i : NativeRows F c₂ => normalCoreIdentity.onePointCongr
  obtain ⟨cal,hcal,hcalclass,hfixedclass⟩:=hfixed eY
  refine ⟨oα,(fun i=>rowUnit i*cal i),columnUnit,?_,hcol,?_⟩
  · intro i
    rcases hrow i with h|h <;> rcases hcal i with k|k <;> simp [h,k]
  · intro i j
    dsimp only [nativeEntrySignedProperty]
    intro ν
    apply targetGenerator_primitive.1
    calc
      E i j • targetGenerator=
        integralAbsoluteToRelative 2 targetPoint
          (integralSingularHomologyMap 2
            ((Rt i).comp (originalAttachingFamily (D₃ j) (hOld₃ j) B t ht))
              integralCanonicalSphereClass) := (hvalue i j).symm
      _=integralAbsoluteToRelative 2 targetPoint
          (integralSingularHomologyMap 2
            (tubeReadToTarget (O i) (T i) normalCoreIdentity.onePointCongr
              (sliceMap (Q₃ j) (d₃ j) (z₃ j))) integralCanonicalSphereClass) :=
        congrArg (integralAbsoluteToRelative 2 targetPoint) (hclass i j).symm
      _=(((rowUnit i*cal i)*columnUnit j)*
          tubeIncidenceDegree (Q₃ j) (d₃ j) (e₃ j) (sliceMap (O i) (T i) z₁)) •
            targetGenerator := hfixedclass i j z₁ (z₃ j)
      _=(((rowUnit i*cal i)*columnUnit j)*
          tubeIncidenceDegree (Q₃ j) (d₃ j) (e₃ j)
            (originalParallelBeltFamily
              (indexTwoChart (F.interior.D i.val.val) i.property) (hOld₂ i) B α hα ν)) •
            targetGenerator := by rw [hdegree i j ν]

#print axioms coherentEntries_of_physical
end Poincare4D.ActualOriginalSignedMatrix
