import OriginalMatrixReadNaturality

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

/-- The SAME old working class has the actual matrix-entry value. Z is
only the already-proved old working-read class, not a desired entry value.
The final original caller supplies every hypothesis from its retained tuple. -/
theorem oldWorkingRead_entry_value
    (F : JointFamily U g f₀ f₁ u v N)
    (A₂ : JointRoundings F c₂ ρ₂) (a₂ : A₂.cut.adjunction≃ₜupperCarrier F A₂)
    (C₂ : ReadGeometry F A₂ a₂) (A : JointRoundings F c ρ)
    (a : A.cut.adjunction≃ₜupperCarrier F A)
    (p₂ : InteriorAt (g:=g) (u:=u) (v:=v) c₂) (h₂ : F.interior.k p₂.val=2)
    (R₂ : C(upperCarrier F A₂,OnePoint OpenCore))
    (hR : upperSelectedReadSpecification A₂.cut a₂ p₂ h₂ R₂)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₃ : F.interior.k p.val=3)
    (hαβ : c₂+A₂.b/4≤c-A.cut.δ)
    (Sret : StrongSublevelRetraction g (c₂+A₂.b/4) (c-A.cut.δ) hαβ)
    (Q : C(A.cut.lowerSet,OnePoint OpenCore)) (hQ : Q=R₂.comp Sret.retract)
    (H : A.cut.lowerSet≃ₜtransportedCutLower F A.cut a)
    (hH : ∀x,(H x).val=a (A.cut.lowerCopy x))
    (Rtilde : C(transportedCutLower F A.cut a,OnePoint OpenCore))
    (hRtilde : Rtilde=Q.comp
      (⟨H.symm,H.symm.continuous⟩ : C(transportedCutLower F A.cut a,A.cut.lowerSet)))
    (K : C(CoreDisk,upperCarrier F A))
    (hK : MapsTo K coreBoundary (transportedCutLower F A.cut a))
    (hKpoint : ∀q,K q=a (A.cut.cellCopy ⟨.inl p,
      threeCellParameters F p h₃ (q,closedCellCenter 2)⟩))
    (Z : integralSingularHomology 2 (OnePoint OpenCore))
    (hZ : integralSingularHomologyMap 2 Rtilde
      (integralRelativeConnecting 2 (transportedCutLower F A.cut a)
        (integralRelativeHomologyMap 3 K hK coreFundamentalClass))=Z) :
    integralAbsoluteToRelative 2 targetPoint Z=
      adjacentBoundaryEntry F A₂ a₂ C₂ A a hαβ Sret ⟨.inl p₂,h₂⟩ ⟨.inl p,h₃⟩ • targetGenerator := by
  have hclass:=nativePacketClass_eq_basis_single F A a p h₃ K hK hKpoint
  simp only [colevelThreeBasisMap,Finsupp.linearCombination_single,one_smul] at hclass
  have hn:=oldTransportedRead_geometricBoundary_naturality F A₂ a₂ C₂ A a p₂ h₂ R₂ hR
    hαβ Sret Q hQ H hH Rtilde hRtilde (integralRelativeHomologyMap 3 K hK coreFundamentalClass)
  have hc:=(actual_adjacent_colevel_boundary P U g f₀ f₁ u v c₂ c ρ₂ ρ N F A₂ a₂ C₂ A a hαβ Sret).2.2
    p₂ h₂ R₂ hR ⟨.inl p,h₃⟩
  calc
    integralAbsoluteToRelative 2 targetPoint Z=
        integralAbsoluteToRelative 2 targetPoint
          (integralSingularHomologyMap 2 Rtilde
            (integralRelativeConnecting 2 (transportedCutLower F A.cut a)
              (integralRelativeHomologyMap 3 K hK coreFundamentalClass))) :=
      congrArg (integralAbsoluteToRelative 2 targetPoint) hZ.symm
    _=integralRelativeHomologyMap 2 R₂ (chosenRead_maps F A₂ a₂ p₂ h₂ R₂ hR)
        (geometricBoundary F A₂ a₂ A a C₂.smooth.continuous hαβ Sret
          (integralRelativeHomologyMap 3 K hK coreFundamentalClass)) := hn
    _=_ := by
      rw [hclass]
      exact hc

#print axioms oldWorkingRead_entry_value
end Poincare4D.ActualOriginalColevelBoundaryMatrix
