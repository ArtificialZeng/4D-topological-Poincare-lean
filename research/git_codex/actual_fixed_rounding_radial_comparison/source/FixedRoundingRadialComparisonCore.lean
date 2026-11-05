import FixedRoundingRadialProducer

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualFixedRoundingRadialComparison

open DifferentialGeometry.Topology DifferentialGeometry.Topology.Handle DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperCobordism ProperJointHandles AllStrataCommonCut CommonEndCutProducer
open ProperMorseHandleCharts ProperMorseHandleAttachment OriginalSmoothSphereTubes
open ActualJointRoundingContract ActualAllStrataPairPasting ActualJointGlobalRegularFamily
open ActualJointDeepTransport HCAllStrataCriticalValueContract NativeComparisonTransport
open ControlledAllStrataAttachment NativeJointSuspension
open ActualOriginalUpperSelectedRead ActualOriginalSelectedCellCollapse ActualOriginalTwoHandleCollapse
open ActualOriginalCommonDeepPair ActualOriginalTwoCoreRelativeRead ActualOriginalCellularReadNormalization
open ActualConstructedCellLevelTrace ActualOriginalHandleBoundary ActualOriginalThreeCoreBoundaryRadial
open ActualSphereHomologyOutwardComparison
open ActualOriginalThreeCoreConnecting ActualNativeAttachingGapFlow
open RegularLevelSmoothTransport ActualOriginalSphereIdentification ActualRegularMiddleLevelSmooth
open ActualRegularMiddleLevelBoundary ActualMorseLevelSpheres ActualSmoothMorseNormalProducts
open ActualOriginalNativeThreeBoundary ActualOriginalUpperLevelNormalProduct ActualSameBandReadExtension
open ActualRetainedCocoreFinishHomotopy ActualSmallNativeBeltBandShell ActualModelZeroCocoreAxis
open NormalTubeParallelTransversality FramedSphereTransport ActualOriginalParallelCollapseHomotopy
open ActualOriginalSameBandSmallNativeBelt ActualSuspensionChoiceIsotopy
open ActualTubeCorrection RelativeMarkedTrace ActualFreeFaceLevelIsotopy
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
  {U : Opens P} {g : CappedCylinder (U : Set P) → ℝ}
  {f₀ : P → ℝ} {f₁ : U → ℝ} {u v c ρ : ℝ}
  {N : Set (CappedCylinder (U : Set P))}

/-- Complete concrete actualChoice data, using the genuinely constructed
SAME-A radial T. Current S and every original source parameter are retained. -/
theorem fixedRoundingRadialComparisonProperty_holds
    (F : JointFamily U g f₀ f₁ u v N) (A : JointRoundings F c ρ)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (hsub : ∀d : ℝ,IsCompact {x : CappedCylinder (U:Set P) | g x≤d})
    (S : GeneralComparisonSuspension U (normalizedFamily A) (A.b/200))
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₂ : F.interior.k p.val=2) :
    fixedRoundingRadialComparisonProperty F A S p h₂ := by
  obtain ⟨T,hTO,hactive,hfix,hfull⟩ :=
    exists_fixed_radial_suspension F A hg hsub S p h₂
  refine ⟨T,?_⟩
  dsimp only [fixedRoundingRadialData]
  refine ⟨hTO,hactive,hfix,hfull,
    actual_suspension_choice_isotopy P U (normalizedFamily A) (A.b/200) (A.b/200) S T,
    actual_suspension_choice_nonpositive P U (normalizedFamily A) (A.b/200) (A.b/200) S T,
    actualChoice_zero S T,actualChoice_one S T,
    actualChoice_continuous S T,actualChoice_inverse_continuous S T,
    (fun _ _=>rfl),(fun _ _=>rfl),actualChoice_ends S T,actualChoice_inverse_ends S T,
    S.active_compact.union T.active_compact,actualChoice_off_union S T,
    actualChoice_zero_iff S T,actualChoice_nonpositive_iff S T,?_,
    actualZeroChoice_continuous S T,actualZeroChoice_inverse_continuous S T,
    (fun _ _=>rfl),(fun _ _=>rfl),actualZeroChoice_one S T,
    actualNonpositiveChoice_continuous S T,actualNonpositiveChoice_inverse_continuous S T,
    (fun _ _=>rfl),(fun _ _=>rfl),actualNonpositiveChoice_one S T,?_⟩
  · intro s x
    constructor
    · simpa only [normalizedFamily_one,sub_sub,sub_eq_zero] using actualChoice_zero_iff S T s x
    · simpa only [normalizedFamily_one,sub_sub,sub_nonpos] using actualChoice_nonpositive_iff S T s x
  · intro q hq
    rw [actualChoice_zero]
    change T.endpointHomeomorph (S.endpointHomeomorph.symm
      (S.endpointHomeomorph ((A.DI p).χ (freeFaceModel A p q))))=_
    rw [Homeomorph.symm_apply_apply]
    exact hfull q hq

/-- Whole original adjunction constructor relation, for EVERY source point.
It follows from actual old E/e/a equations, not a new successful source input. -/
theorem fixedRoundingRadialSourceProperty_holds
    (F : JointFamily U g f₀ f₁ u v N) (A : JointRoundings F c ρ)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (hsub : ∀d : ℝ,IsCompact {x : CappedCylinder (U:Set P) | g x≤d})
    (S : GeneralComparisonSuspension U (normalizedFamily A) (A.b/200))
    (E : CappedCylinder (U:Set P)≃ₜCappedCylinder (U:Set P))
    (hE : E=S.endpointHomeomorph)
    (e : (A.cut.lowerSet∪range A.cut.allCellMap : Set (CappedCylinder (U:Set P))) ≃ₜ
      ({x : CappedCylinder (U:Set P) | g x≤c+A.b/4} : Set _))
    (hevalue : ∀x,(e x).val=E (controlledAllStrataPastingHomeomorph A x).val)
    (a : A.cut.adjunction≃ₜ({x : CappedCylinder (U:Set P) | g x≤c+A.b/4} : Set _))
    (ha : ∀z,(a z).val=(e (A.cut.unionHomeomorph hg.continuous z)).val)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₂ : F.interior.k p.val=2) :
    fixedRoundingRadialSourceProperty F A S a hg.continuous p h₂ := by
  obtain ⟨T,hT⟩ := fixedRoundingRadialComparisonProperty_holds F A hg hsub S p h₂
  refine ⟨T,hT,?_⟩
  intro z
  have hbuild : (a z).val=S.endpointHomeomorph
      (controlledAllStrataPastingHomeomorph A (A.cut.unionHomeomorph hg.continuous z)).val := by
    rw [ha,hevalue,hE]
  rw [actualChoice_zero]
  change T.endpointHomeomorph (S.endpointHomeomorph.symm (a z).val)=_
  rw [hbuild,Homeomorph.symm_apply_apply]

theorem fixedRoundingRadialComparisonTarget_holds : fixedRoundingRadialComparisonTarget := by
  intro P _ _ _ _ U g f₀ f₁ u v N F c ρ A hg hsub S p h₂
  exact fixedRoundingRadialComparisonProperty_holds F A hg hsub S p h₂

#print axioms fixedRoundingRadialComparisonProperty_holds
#print axioms fixedRoundingRadialSourceProperty_holds
#print axioms fixedRoundingRadialComparisonTarget_holds
end Poincare4D.ActualFixedRoundingRadialComparison
