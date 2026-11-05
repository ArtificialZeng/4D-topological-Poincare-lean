import OriginalColevelBoundaryMatrixTarget
import AdjacentColevelBoundaryMain
import ColevelThreeNativeColumnMain

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualOriginalColevelBoundaryMatrix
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

open ActualNativeThreeLowerRead ActualColevelThreeNativeColumn

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
/-- The entire lower homeomorphism is forced by its actual point formula.
No equality of the whole literal and transported lower sets is asserted. -/
theorem oldLowerHomeomorph_eq_actual
    (F : JointFamily U g f₀ f₁ u v N) (A : JointRoundings F c ρ)
    (a : A.cut.adjunction≃ₜupperCarrier F A) (hg : Continuous g)
    (H : A.cut.lowerSet≃ₜtransportedCutLower F A.cut a)
    (hH : ∀x,(H x).val=a (A.cut.lowerCopy x)) :
    H=wholeLowerHomeomorph F A a hg := by
  apply Homeomorph.ext
  intro x
  apply Subtype.ext
  exact (hH x).trans (wholeLowerHomeomorph_point F A a hg x).symm

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
/-- SAME old readBeta, retraction and whole lower homeomorphism give the
actual map used in geometricBoundary, by literal function composition. -/
theorem oldTransportedRead_eq_boundary_composition
    (F : JointFamily U g f₀ f₁ u v N)
    (A₂ : JointRoundings F c₂ ρ₂) (a₂ : A₂.cut.adjunction≃ₜupperCarrier F A₂)
    (C₂ : ReadGeometry F A₂ a₂) (A : JointRoundings F c ρ)
    (a : A.cut.adjunction≃ₜupperCarrier F A)
    (hαβ : c₂+A₂.b/4≤c-A.cut.δ)
    (Sret : StrongSublevelRetraction g (c₂+A₂.b/4) (c-A.cut.δ) hαβ)
    (R₂ : C(upperCarrier F A₂,OnePoint OpenCore))
    (Q : C(A.cut.lowerSet,OnePoint OpenCore)) (hQ : Q=R₂.comp Sret.retract)
    (H : A.cut.lowerSet≃ₜtransportedCutLower F A.cut a)
    (hH : ∀x,(H x).val=a (A.cut.lowerCopy x))
    (Rtilde : C(transportedCutLower F A.cut a,OnePoint OpenCore))
    (hRtilde : Rtilde=Q.comp
      (⟨H.symm,H.symm.continuous⟩ : C(transportedCutLower F A.cut a,A.cut.lowerSet))) :
    Rtilde=R₂.comp (lowerThreeToUpperTwo F A₂ A a C₂.smooth.continuous hαβ Sret) := by
  rw [hRtilde,hQ,oldLowerHomeomorph_eq_actual F A a C₂.smooth.continuous H hH]
  apply ContinuousMap.ext
  intro x
  rfl

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
/-- Genuine naturality compares ANY actual relative source class. This is
an equality of real maps, with no desired entry/read value as an input. -/
theorem oldTransportedRead_geometricBoundary_naturality
    (F : JointFamily U g f₀ f₁ u v N)
    (A₂ : JointRoundings F c₂ ρ₂) (a₂ : A₂.cut.adjunction≃ₜupperCarrier F A₂)
    (C₂ : ReadGeometry F A₂ a₂) (A : JointRoundings F c ρ)
    (a : A.cut.adjunction≃ₜupperCarrier F A)
    (p₂ : InteriorAt (g:=g) (u:=u) (v:=v) c₂) (h₂ : F.interior.k p₂.val=2)
    (R₂ : C(upperCarrier F A₂,OnePoint OpenCore))
    (hR : upperSelectedReadSpecification A₂.cut a₂ p₂ h₂ R₂)
    (hαβ : c₂+A₂.b/4≤c-A.cut.δ)
    (Sret : StrongSublevelRetraction g (c₂+A₂.b/4) (c-A.cut.δ) hαβ)
    (Q : C(A.cut.lowerSet,OnePoint OpenCore)) (hQ : Q=R₂.comp Sret.retract)
    (H : A.cut.lowerSet≃ₜtransportedCutLower F A.cut a)
    (hH : ∀x,(H x).val=a (A.cut.lowerCopy x))
    (Rtilde : C(transportedCutLower F A.cut a,OnePoint OpenCore))
    (hRtilde : Rtilde=Q.comp
      (⟨H.symm,H.symm.continuous⟩ : C(transportedCutLower F A.cut a,A.cut.lowerSet)))
    (ξ : integralRelativeHomology 3 (transportedLowerCut F A a)) :
    integralAbsoluteToRelative 2 targetPoint
      (integralSingularHomologyMap 2 Rtilde
        (integralRelativeConnecting 2 (transportedLowerCut F A a) ξ))=
    integralRelativeHomologyMap 2 R₂ (chosenRead_maps F A₂ a₂ p₂ h₂ R₂ hR)
      (geometricBoundary F A₂ a₂ A a C₂.smooth.continuous hαβ Sret ξ) := by
  let f:=lowerThreeToUpperTwo F A₂ A a C₂.smooth.continuous hαβ Sret
  let z:=integralRelativeConnecting 2 (transportedLowerCut F A a) ξ
  have heq:=oldTransportedRead_eq_boundary_composition F A₂ a₂ C₂ A a hαβ Sret
    R₂ Q hQ H hH Rtilde hRtilde
  have hcomp:=LinearMap.congr_fun (integralSingularHomologyMap_comp 2 f R₂) z
  have hnat:=LinearMap.congr_fun
    (integralAbsoluteToRelative_natural 2 R₂ (chosenRead_maps F A₂ a₂ p₂ h₂ R₂ hR))
    (integralSingularHomologyMap 2 f z)
  change integralAbsoluteToRelative 2 targetPoint (integralSingularHomologyMap 2 Rtilde z)=
    integralRelativeHomologyMap 2 R₂ (chosenRead_maps F A₂ a₂ p₂ h₂ R₂ hR)
      (integralAbsoluteToRelative 2 (transportedLowerCut F A₂ a₂)
        (integralSingularHomologyMap 2 f z))
  rw [heq]
  exact (congrArg (integralAbsoluteToRelative 2 targetPoint) hcomp).trans hnat

#print axioms oldLowerHomeomorph_eq_actual
#print axioms oldTransportedRead_eq_boundary_composition
#print axioms oldTransportedRead_geometricBoundary_naturality
end Poincare4D.ActualOriginalColevelBoundaryMatrix
