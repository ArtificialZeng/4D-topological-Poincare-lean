import OriginalNativeThreeBoundaryTarget
import OriginalThreeCoreConnectingMain
import NativeAttachingGapFlowMain

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualOriginalNativeThreeBoundary

open DifferentialGeometry.Topology DifferentialGeometry.Topology.Handle DifferentialGeometry.Topology.Morse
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
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

open ActualOriginalThreeCoreConnecting ActualNativeAttachingGapFlow
open RegularLevelSmoothTransport ActualOriginalSphereIdentification ActualRegularMiddleLevelSmooth
open ActualRegularMiddleLevelBoundary ActualMorseLevelSpheres ActualSmoothMorseNormalProducts

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
  {U : Opens P} {g : CappedCylinder (U:Set P) → ℝ}
  {f₀ : P → ℝ} {f₁ : U → ℝ} {u v c ε : ℝ}
  {N : Set (CappedCylinder (U:Set P))}

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] in
/-- True cut-height control on the SAME original chart. Only the scalar
critical value is compared with c; the chart is never reselected or rewritten. -/
theorem oldLevel_le_literalCut
    (F : JointFamily U g f₀ f₁ u v N) (T : CutFamily F c ε)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₃ : F.interior.k p.val=3) :
    g p.val.val-handleHeight (indexThreeChart (F.interior.D p.val) h₃)≤c-T.δ := by
  calc
    g p.val.val-handleHeight (indexThreeChart (F.interior.D p.val) h₃)=
        c-handleHeight (indexThreeChart (F.interior.D p.val) h₃) :=
      congrArg (fun r : ℝ=>r-handleHeight (indexThreeChart (F.interior.D p.val) h₃)) p.property
    _≤c-T.δ := sub_le_sub_left (cut_delta_lt_three_height F T p h₃).le c

/-- Actual junction of the true normalized3core LES producer and the SAME-B
full native flow. The literal lower carries the trajectory; its actual a/lowerCopy
transport carries the boundary pair and BOTH true LES values. -/
theorem nativeThreeBoundaryProperty_holds
    (F : JointFamily U g f₀ f₁ u v N) (T : CutFamily F c ε)
    {Y : Set (CappedCylinder (U:Set P))} (a : T.adjunction≃ₜY)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₃ : F.interior.k p.val=3)
    (lo hi : ℝ) (R : RegularBand U g lo hi)
    (hband : g p.val.val-handleHeight (indexThreeChart (F.interior.D p.val) h₃)∈Icc lo hi)
    (B : SmoothTransportFamily U g hg lo hi R) (t : ℝ) (ht : t∈Icc lo hi)
    (htLower : t≤c-T.δ) : nativeThreeBoundaryProperty F T a hg p h₃ lo hi R hband B t ht := by
  let D₃ := indexThreeChart (F.interior.D p.val) h₃
  have hLo : g p.val.val-handleHeight D₃≤c-T.δ := oldLevel_le_literalCut F T p h₃
  obtain ⟨K,hKpoint,hK,ℓ,hℓ,bOld,hbOld,radialH,hRadial,hOldLES⟩ :=
    threeCoreConnectingProperty_holds F T a hg.continuous p h₃
  obtain ⟨hgap,oldLiteral,n,hOldPoint,_hOldNative,hn,hOldLevel,hnLevel,
    flowH,hFlowZero,hFlowOne,hFlowPoint,hFlowMaps,hFlowLevel,hFlowEnds,_hFlowClass⟩ :=
    actual_native_attaching_gap_flow P U g hg lo hi R (g p.val.val) D₃ hband B t ht
      (c-T.δ) hLo htLower
  have hOldLiteral : oldLiteral=oldBoundaryMap F T p h₃ := by
    apply ContinuousMap.ext
    intro z
    apply Subtype.ext
    exact hOldPoint z
  subst oldLiteral
  let trajectory : C(unitInterval×CoreSphere,T.lowerSet) := flowH.toContinuousMap
  let bNative : C(CoreSphere,transportedCutLower F T a) := ℓ.comp n
  let transportedH : bOld.Homotopy bNative := by
    let H : C(unitInterval×CoreSphere,transportedCutLower F T a) := ℓ.comp trajectory
    refine {toContinuousMap := H,map_zero_left := ?_,map_one_left := ?_}
    · intro z
      change ℓ (flowH (0,z))=bOld z
      exact (congrArg ℓ (hFlowZero z)).trans (hbOld z).symm
    · intro z
      change ℓ (flowH (1,z))=ℓ (n z)
      exact congrArg ℓ (hFlowOne z)
  have hNativeLES : integralRelativeConnecting 2 (transportedCutLower F T a)
      (integralRelativeHomologyMap 3 K hK coreFundamentalClass)=
        integralSingularHomologyMap 2 bNative integralCanonicalSphereClass :=
    hOldLES.trans (congrArg (fun f=>f integralCanonicalSphereClass)
      (integralSingularHomologyMap_homotopic 2 ⟨transportedH⟩))
  refine ⟨hLo,K,hKpoint,hK,ℓ,hℓ,n,hn,hnLevel,bOld,bNative,hbOld,(fun _=>rfl),
    radialH,hRadial,hgap,trajectory,?_,?_,?_,?_,?_,?_,transportedH,(fun _ _=>rfl),hOldLES,hNativeLES⟩
  · exact hFlowZero
  · exact hFlowOne
  · exact hFlowPoint
  · exact hFlowMaps
  · exact hFlowLevel
  · exact hFlowEnds

#print axioms oldLevel_le_literalCut
#print axioms nativeThreeBoundaryProperty_holds
end Poincare4D.ActualOriginalNativeThreeBoundary
