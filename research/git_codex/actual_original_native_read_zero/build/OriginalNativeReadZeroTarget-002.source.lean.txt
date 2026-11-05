import AdjacentRadialReadClassMain
import NativeTubeRoleReadZeroMain
import RadialNativeSourceIdentityMain

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualOriginalNativeReadZero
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

open ActualOriginalAdjacentStageRead ActualRadialReadCollapse ActualRadialReadNormalProduct ActualFixedRoundingRadialComparison
open ActualSuspensionChoiceIsotopy DifferentialGeometry.Topology.Morse.CellAttachment
open ActualAdjacentRadialReadClass ActualNativeTubeRoleReadZero ActualRadialNativeSourceIdentity
open OriginalCountableMorseDecomposition CountableMorseSupplier
open ActualOriginalNormalTubeCollapse ActualOriginalHomologicalIncidence ManifoldRelativeImmersion
open FramedSphereTransport
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
  {U : Opens P} {g : CappedCylinder (U:Set P) → ℝ}
  {f₀ : P → ℝ} {f₁ : U → ℝ} {u v : ℝ}
  {N : Set (CappedCylinder (U:Set P))}



variable {c ρ : ℝ}



/-- Actual old-direction native count, compared with SAME working read class.
Only original data appear in the eventual original target, never an assumed zero. -/
def nativeOriginalReadZeroProperty
    (F : JointFamily U g f₀ f₁ u v N) (c₂ c₃ : ℝ)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (p₂ : InteriorAt (g:=g) (u:=u) (v:=v) c₂) (hk₂ : F.interior.k p₂.val=2)
    (p₃ : InteriorAt (g:=g) (u:=u) (v:=v) c₃) (hk₃ : F.interior.k p₃.val=3)
    (lo hi : ℝ) (Rband : RegularBand U g lo hi)
    (hOld₂ : g p₂.val.val+(handleRadius (indexTwoChart (F.interior.D p₂.val) hk₂))^2/2∈Icc lo hi)
    (hOld₃ : g p₃.val.val-handleHeight (indexThreeChart (F.interior.D p₃.val) hk₃)∈Icc lo hi)
    (α : ℝ) (hα : α∈Icc lo hi)
    (B : SmoothTransportFamily U g hg lo hi Rband) (t : ℝ) (ht : t∈Icc lo hi)
    (Rt : C(FullLevel U g t,OnePoint OpenCore)) : Prop :=
  let D₂:=indexTwoChart (F.interior.D p₂.val) hk₂
  let D₃:=indexThreeChart (F.interior.D p₃.val) hk₃
  let _:=bandLevelChartedSpace Rband hg (g p₃.val.val-handleHeight D₃) hOld₃
  let _:=bandLevelChartedSpace Rband hg α hα
  let _:=bandLevelChartedSpace Rband hg t ht
  let _ : IsManifold JFour ∞ (FullLevel U g α) := actualFullLevel_isManifold U g hg α
    (bandInteriorRegular Rband α hα) (bandBottomRegular Rband α hα) (bandTopRegular Rband α hα)
  let Q₃:=transportedTubeOpen (B.maps _ hOld₃ α hα) (attachingTubeOpen U g D₃)
  let d₃:=bandAttachingTube D₃ hOld₃ B α hα
  let e₃:=normalDiskOnePointSphere (handleRadius D₃) (beltNormalRadius_pos D₃)
  ∀ν : NormalBall (handleRadius D₂),
    (integralSingularHomologyMap 2
      (Rt.comp (originalAttachingFamily D₃ hOld₃ B t ht)) integralCanonicalSphereClass=0 ↔
      tubeIncidenceDegree Q₃ d₃ e₃ (originalParallelBeltFamily D₂ hOld₂ B α hα ν)=0)

def originalNativeReadZeroStageProperty
    (F : JointFamily U g f₀ f₁ u v N) (c₂ c₃ η : ℝ)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (p₂ : InteriorAt (g:=g) (u:=u) (v:=v) c₂) (hk₂ : F.interior.k p₂.val=2)
    (p₃ : InteriorAt (g:=g) (u:=u) (v:=v) c₃) (hk₃ : F.interior.k p₃.val=3) : Prop :=
∃W₂ : StageWitness F c₂ η hg,∃W₃ : StageWitness F c₃ η hg,
  let D₂ := indexTwoChart (F.interior.D p₂.val) hk₂
  let D₃ := indexThreeChart (F.interior.D p₃.val) hk₃
  let α := c₂+W₂.A.b/4
  let β := c₃-W₃.A.cut.δ
  let σ₂ := g p₂.val.val+(handleRadius D₂)^2/2
  let σ₃ := g p₃.val.val-handleHeight D₃
  let t := (c₂+c₃)/2
  ∃Rband : RegularBand U g α β,
  ∃B : SmoothTransportFamily U g hg α β Rband,
    c₂<α ∧ α<σ₂ ∧ σ₂<t ∧ t<σ₃ ∧ σ₃<β ∧ β<c₃ ∧
    α∈Icc α β ∧ σ₂∈Icc α β ∧ σ₃∈Icc α β ∧ t∈Icc α β ∧
    α≤t ∧ t≤c₃-W₃.A.cut.δ ∧ t<c₃-W₃.A.b ∧
    ∃hα : α∈Icc α β,∃hβ : β∈Icc α β,∃hαβ : α≤β,
    ∃R₂ : C(upperCarrier F W₂.A,OnePoint OpenCore),
      ChosenStageRead F W₂.A W₂.a hg p₂ hk₂ R₂ ∧
      ∃Sret : StrongSublevelRetraction g α β hαβ,
      ∃readβ : C(SublevelSpace g β,OnePoint OpenCore),
        BandReadFacts hg Rband α β hα hβ hαβ B (c₂-W₂.A.b) R₂ Sret readβ ∧
        ∃hOld₃ : σ₃∈Icc α β,∃ht : t∈Icc α β,
        let _ := bandLevelChartedSpace Rband hg α hα
        let _ := bandLevelChartedSpace Rband hg t ht
        ∃Rt : C(FullLevel U g t,OnePoint OpenCore),
          (∀x,Rt x=readβ ⟨x.val,by change g x.val≤β;rw [x.property];exact ht.2⟩) ∧
          (∀x,Rt x=R₂ ⟨((B.maps α hα t ht).symm x).val,
            ((B.maps α hα t ht).symm x).property.le⟩) ∧
          (∀x : FullLevel U g α,Rt (B.maps α hα t ht x)=R₂ ⟨x.val,x.property.le⟩) ∧
          (nativeThreeWorkingReadProperty F W₃.A W₃.a hg p₃ hk₃ α β Rband hOld₃ B t ht readβ Rt ∧
          sameStageRadialBandReadProperty F c₂ η hg W₂ p₂ hk₂ R₂ α β Rband hα B t ht Rt ∧
          ∃hOld₂ : σ₂∈Icc α β,
            nativeOriginalReadZeroProperty F c₂ c₃ hg p₂ hk₂ p₃ hk₃ α β Rband hOld₂ hOld₃ α hα B t ht Rt)

/-- SAME original realization internally supplies its geometry and orientation;
no desired incidence vanishing/degree/zero/unit/framing input is allowed. -/
def originalNativeReadZeroTarget : Prop :=
  ∀ (P : Type) [TopologicalSpace P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
    (U : Opens P) (R : OriginalRealization U)
    (u v : ℝ) (N : Set (CappedCylinder (U:Set P)))
    (F₀ : JointFamily U R.function R.bottom_function R.top_function u v N)
    (_hends : RegularEndpoints (U:=U) (g:=R.function) (f₀:=R.bottom_function)
      (f₁:=R.top_function) (u:=u) (v:=v)),
    let F:=refinedJointFamily R.data F₀
    ∀i j : valueIndex F,i.val+1=j.val →
    let c₂:=value F i
    let c₃:=value F j
    ∀p₂ : InteriorAt (g:=R.function) (u:=u) (v:=v) c₂,∀hk₂ : F.interior.k p₂.val=2,
    ∀p₃ : InteriorAt (g:=R.function) (u:=u) (v:=v) c₃,∀hk₃ : F.interior.k p₃.val=3,
      originalNativeReadZeroStageProperty F c₂ c₃ ((c₃-c₂)/8) R.data.smooth p₂ hk₂ p₃ hk₃

#print axioms nativeOriginalReadZeroProperty
#print axioms originalNativeReadZeroStageProperty
#print axioms originalNativeReadZeroTarget
end Poincare4D.ActualOriginalNativeReadZero
