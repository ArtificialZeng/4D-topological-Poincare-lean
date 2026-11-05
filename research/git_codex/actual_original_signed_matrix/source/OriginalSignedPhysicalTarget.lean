import OriginalSignedMatrixTarget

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

abbrev NativeRows (F : JointFamily U g f₀ f₁ u v N) (c₂ : ℝ) :=
  {p₂ : InteriorAt (g:=g) (u:=u) (v:=v) c₂ // F.interior.k p₂.val=2}
abbrev NativeColumns (F : JointFamily U g f₀ f₁ u v N) (c₃ : ℝ) :=
  {p₃ : InteriorAt (g:=g) (u:=u) (v:=v) c₃ // F.interior.k p₃.val=3}

/-- Actual shared-level families: ONE orientation, ONE real radial tube per
row and the literal original transported attaching tube per column. Exact
working classes and true signed forward degrees are OUTPUTS, not assumptions. -/
def originalPhysicalFamilyProperty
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
    (Rt : ∀_i : NativeRows F c₂,C(FullLevel U g ((c₂+c₃)/2),OnePoint OpenCore)) : Prop :=
  let α:=c₂+W₂.A.b/4
  let t:=(c₂+c₃)/2
  let _:=bandLevelChartedSpace Rband hg α hα
  let _:=bandLevelChartedSpace Rband hg t ht
  let _ : IsManifold JFour ∞ (FullLevel U g α) := actualFullLevel_isManifold U g hg α
    (bandInteriorRegular Rband α hα) (bandBottomRegular Rband α hα) (bandTopRegular Rband α hα)
  let D₂:=fun i : NativeRows F c₂ => indexTwoChart (F.interior.D i.val.val) i.property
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
  ∃oα : DifferentialGeometry.ManifoldOrientation JFour (FullLevel U g α) 4,
  ∃O : NativeRows F c₂→Opens (FullLevel U g α),
  ∃T : ∀i : NativeRows F c₂,NormalSphereProduct 1 ≃ₘ⟮NormalProductModel,JFour⟯ O i,
    (∀(i : NativeRows F c₂) (j : NativeColumns F c₃),
      integralSingularHomologyMap 2
        (tubeReadToTarget (O i) (T i) normalCoreIdentity.onePointCongr
          (sliceMap (Q₃ j) (d₃ j) (z₃ j))) integralCanonicalSphereClass=
      integralSingularHomologyMap 2
        ((Rt i).comp (originalAttachingFamily (D₃ j) (hOld₃ j) B t ht)) integralCanonicalSphereClass) ∧
    ∀(i : NativeRows F c₂) (j : NativeColumns F c₃) (ν : NormalBall (handleRadius (D₂ i))),
      tubeIncidenceDegree (Q₃ j) (d₃ j) (e₃ j) (sliceMap (O i) (T i) z₁)=
        tubeIncidenceDegree (Q₃ j) (d₃ j) (e₃ j)
          (originalParallelBeltFamily (D₂ i) (hOld₂ i) B α hα ν)

/-- Bounded physical-family contract. Only the real old radial outputs and
old geometric band memberships are inputs to this helper, never class/sign/count
success. The full ORIGINAL caller supplies them internally from ONE old tuple. -/
def originalPhysicalFamilyTarget : Prop :=
  ∀ (P : Type) [TopologicalSpace P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] [SimplyConnectedSpace P]
    (U : Opens P) (g : CappedCylinder (U:Set P)→ℝ) (f₀ : P→ℝ) (f₁ : U→ℝ)
    (u v c₂ c₃ η : ℝ) (N : Set (CappedCylinder (U:Set P)))
    (F : JointFamily U g f₀ f₁ u v N)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (_hsub : ∀q : ℝ,IsCompact {x : CappedCylinder (U:Set P) | g x≤q})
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
    (R₂ : ∀_i : NativeRows F c₂,C(upperCarrier F W₂.A,OnePoint OpenCore))
    (Rt : ∀_i : NativeRows F c₂,C(FullLevel U g ((c₂+c₃)/2),OnePoint OpenCore))
    (_hradial : ∀i : NativeRows F c₂,sameStageRadialBandReadProperty F c₂ η hg W₂ i.val i.property
      (R₂ i) (c₂+W₂.A.b/4) (c₃-W₃.A.cut.δ) Rband hα B ((c₂+c₃)/2) ht (Rt i)),
    originalPhysicalFamilyProperty F c₂ c₃ η hg W₂ W₃ Rband B hα ht hOld₂ hOld₃ Rt

#print axioms originalPhysicalFamilyProperty
#print axioms originalPhysicalFamilyTarget
end Poincare4D.ActualOriginalSignedMatrix
