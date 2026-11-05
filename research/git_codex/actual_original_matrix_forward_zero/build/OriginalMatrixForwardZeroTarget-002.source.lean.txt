import OriginalColevelBoundaryMatrixMain
import OriginalNativeReadZeroCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualOriginalMatrixForwardZero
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

def nativeEntryForwardZeroProperty
    (F : JointFamily U g f₀ f₁ u v N) (c₂ c₃ : ℝ)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (p₂ : InteriorAt (g:=g) (u:=u) (v:=v) c₂) (hk₂ : F.interior.k p₂.val=2)
    (p₃ : InteriorAt (g:=g) (u:=u) (v:=v) c₃) (hk₃ : F.interior.k p₃.val=3)
    (lo hi : ℝ) (Rband : RegularBand U g lo hi)
    (hOld₂ : g p₂.val.val+(handleRadius (indexTwoChart (F.interior.D p₂.val) hk₂))^2/2∈Icc lo hi)
    (hOld₃ : g p₃.val.val-handleHeight (indexThreeChart (F.interior.D p₃.val) hk₃)∈Icc lo hi)
    (α : ℝ) (hα : α∈Icc lo hi)
    (B : SmoothTransportFamily U g hg lo hi Rband) (t : ℝ) (ht : t∈Icc lo hi)
    (_Rt : C(FullLevel U g t,OnePoint OpenCore)) (entry : ℤ) : Prop :=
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
    (entry=0 ↔
      tubeIncidenceDegree Q₃ d₃ e₃ (originalParallelBeltFamily D₂ hOld₂ B α hα ν)=0)

def uniformMatrixForwardZeroRowsProperty
    (F : JointFamily U g f₀ f₁ u v N) (c₂ c₃ η : ℝ)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (W₂ : StageWitness F c₂ η hg) (W₃ : StageWitness F c₃ η hg)
    (Rband : RegularBand U g (c₂+W₂.A.b/4) (c₃-W₃.A.cut.δ))
    (B : SmoothTransportFamily U g hg (c₂+W₂.A.b/4) (c₃-W₃.A.cut.δ) Rband) : Prop :=
let α:=c₂+W₂.A.b/4
  let β:=c₃-W₃.A.cut.δ
  let t:=(c₂+c₃)/2
  ∃hα : α∈Icc α β,∃hβ : β∈Icc α β,∃hαβ : α≤β,
  ∃Sret : StrongSublevelRetraction g α β hαβ,
    Sret=actualSameBandRetraction hg α β hα hβ hαβ B ∧
    sameBandRetractionSpecification hg α β hα hβ hαβ B Sret ∧
    (let D:=adjacentBoundaryMap F W₂.A W₂.a W₂.C W₃.A W₃.a hαβ Sret
     (∀x : AllThree F c₃→₀ℤ,
       colevelBasisMap F W₂.A W₂.a (D x)=
         geometricBoundary F W₂.A W₂.a W₃.A W₃.a W₂.C.smooth.continuous hαβ Sret
           (colevelThreeBasisMap F W₃.A W₃.a x)) ∧
     ∀(x : AllThree F c₃→₀ℤ) (i : AllTwo F c₂),
       D x i=∑j∈x.support,x j*adjacentBoundaryEntry F W₂.A W₂.a W₂.C W₃.A W₃.a hαβ Sret i j) ∧
    ∃R₂ : ∀p₂ : InteriorAt (g:=g) (u:=u) (v:=v) c₂,
      ∀_hk₂ : F.interior.k p₂.val=2,C(upperCarrier F W₂.A,OnePoint OpenCore),
    ∃readβ : ∀p₂ : InteriorAt (g:=g) (u:=u) (v:=v) c₂,
      ∀_hk₂ : F.interior.k p₂.val=2,C(SublevelSpace g β,OnePoint OpenCore),
    (∀p₂ : InteriorAt (g:=g) (u:=u) (v:=v) c₂,
      ∀hk₂ : F.interior.k p₂.val=2,
      ChosenStageRead F W₂.A W₂.a hg p₂ hk₂ (R₂ p₂ hk₂) ∧
      readβ p₂ hk₂=(R₂ p₂ hk₂).comp Sret.retract ∧
      BandReadFacts hg Rband α β hα hβ hαβ B (c₂-W₂.A.b)
        (R₂ p₂ hk₂) Sret (readβ p₂ hk₂) ∧
      ∃hR : upperSelectedReadSpecification W₂.A.cut W₂.a p₂ hk₂ (R₂ p₂ hk₂),
        R₂ p₂ hk₂=actualUpperSelectedRead W₂.A.cut W₂.a p₂ hk₂ W₂.C.smooth.continuous ∧
        ∀ξ : integralRelativeHomology 2 (transportedLowerCut F W₂.A W₂.a),
          integralRelativeHomologyMap 2 (R₂ p₂ hk₂)
            (chosenRead_maps F W₂.A W₂.a p₂ hk₂ (R₂ p₂ hk₂) hR) ξ=
              (colevelCoordinates F W₂.A W₂.a W₂.C ξ) ⟨.inl p₂,hk₂⟩ • targetGenerator) ∧
    ∃ht : t∈Icc α β,
    let _:=bandLevelChartedSpace Rband hg α hα
    let _:=bandLevelChartedSpace Rband hg t ht
    ∃Rt : ∀p₂ : InteriorAt (g:=g) (u:=u) (v:=v) c₂,
      ∀_hk₂ : F.interior.k p₂.val=2,C(FullLevel U g t,OnePoint OpenCore),
    ∀p₂ : InteriorAt (g:=g) (u:=u) (v:=v) c₂,
      ∀hk₂ : F.interior.k p₂.val=2,
      (∀x : FullLevel U g t,Rt p₂ hk₂ x=
        readβ p₂ hk₂ ⟨x.val,by change g x.val≤β;rw [x.property];exact ht.2⟩) ∧
      (∀x : FullLevel U g t,Rt p₂ hk₂ x=
        R₂ p₂ hk₂ ⟨((B.maps α hα t ht).symm x).val,
          ((B.maps α hα t ht).symm x).property.le⟩) ∧
      (∀x : FullLevel U g α,Rt p₂ hk₂ (B.maps α hα t ht x)=
        R₂ p₂ hk₂ ⟨x.val,x.property.le⟩) ∧
      sameStageRadialBandReadProperty F c₂ η hg W₂ p₂ hk₂ (R₂ p₂ hk₂)
        α β Rband hα B t ht (Rt p₂ hk₂) ∧
      ∀p₃ : InteriorAt (g:=g) (u:=u) (v:=v) c₃,
        ∀hk₃ : F.interior.k p₃.val=3,
        ∃hσ₃ : g p₃.val.val-handleHeight (indexThreeChart (F.interior.D p₃.val) hk₃)∈Icc α β,
          (nativeThreeMatrixReadProperty F W₂.A W₂.a W₂.C p₂ hk₂ W₃.A W₃.a hg p₃ hk₃ α β Rband hσ₃
            B t ht (readβ p₂ hk₂) (Rt p₂ hk₂) hαβ Sret) ∧
          ∀hOld₂ : g p₂.val.val+(handleRadius (indexTwoChart (F.interior.D p₂.val) hk₂))^2/2∈Icc α β,
            nativeEntryForwardZeroProperty F c₂ c₃ hg p₂ hk₂ p₃ hk₃ α β Rband hOld₂ hσ₃
              α hα B t ht (Rt p₂ hk₂)
              (adjacentBoundaryEntry F W₂.A W₂.a W₂.C W₃.A W₃.a hαβ Sret
                ⟨.inl p₂,hk₂⟩ ⟨.inl p₃,hk₃⟩)

def originalMatrixForwardZeroTarget : Prop :=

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
    let η:=(c₃-c₂)/8
    ∃W₂ : StageWitness F c₂ η R.data.smooth,∃W₃ : StageWitness F c₃ η R.data.smooth,
    let α:=c₂+W₂.A.b/4
    let β:=c₃-W₃.A.cut.δ
    ∃Rband : RegularBand U R.function α β,
    ∃B : SmoothTransportFamily U R.function R.data.smooth α β Rband,
    uniformBandFacts F c₂ c₃ η R.data.smooth W₂ W₃ ∧
      uniformMatrixForwardZeroRowsProperty F c₂ c₃ η R.data.smooth W₂ W₃ Rband B

/-- Complete retained native witnesses AND actual forward-count output inline. -/
def originalMatrixForwardZeroLiteral : Prop :=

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
    let η:=(c₃-c₂)/8
    ∃W₂ : StageWitness F c₂ η R.data.smooth,∃W₃ : StageWitness F c₃ η R.data.smooth,
    let α:=c₂+W₂.A.b/4
    let β:=c₃-W₃.A.cut.δ
    ∃Rband : RegularBand U R.function α β,
    ∃B : SmoothTransportFamily U R.function R.data.smooth α β Rband,
    (let α:=c₂+W₂.A.b/4
  let β:=c₃-W₃.A.cut.δ
  let t:=(c₂+c₃)/2
  c₂<α ∧ α<t ∧ t<β ∧ β<c₃ ∧
  α∈Icc α β ∧ β∈Icc α β ∧ t∈Icc α β ∧ t<c₃-W₃.A.b ∧
  (∀p₂ : InteriorAt (g:=R.function) (u:=u) (v:=v) c₂,
    ∀hk₂ : F.interior.k p₂.val=2,
    let σ₂:=R.function p₂.val.val+(handleRadius (indexTwoChart (F.interior.D p₂.val) hk₂))^2/2
    α<σ₂ ∧ σ₂<t ∧ σ₂∈Icc α β) ∧
  ∀p₃ : InteriorAt (g:=R.function) (u:=u) (v:=v) c₃,
    ∀hk₃ : F.interior.k p₃.val=3,
    let σ₃:=R.function p₃.val.val-handleHeight (indexThreeChart (F.interior.D p₃.val) hk₃)
    t<σ₃ ∧ σ₃<β ∧ σ₃∈Icc α β) ∧
      (let α:=c₂+W₂.A.b/4
  let β:=c₃-W₃.A.cut.δ
  let t:=(c₂+c₃)/2
  ∃hα : α∈Icc α β,∃hβ : β∈Icc α β,∃hαβ : α≤β,
  ∃Sret : StrongSublevelRetraction R.function α β hαβ,
    Sret=actualSameBandRetraction R.data.smooth α β hα hβ hαβ B ∧
    sameBandRetractionSpecification R.data.smooth α β hα hβ hαβ B Sret ∧
    (let D:=adjacentBoundaryMap F W₂.A W₂.a W₂.C W₃.A W₃.a hαβ Sret
     (∀x : AllThree F c₃→₀ℤ,
       colevelBasisMap F W₂.A W₂.a (D x)=
         geometricBoundary F W₂.A W₂.a W₃.A W₃.a W₂.C.smooth.continuous hαβ Sret
           (colevelThreeBasisMap F W₃.A W₃.a x)) ∧
     ∀(x : AllThree F c₃→₀ℤ) (i : AllTwo F c₂),
       D x i=∑j∈x.support,x j*adjacentBoundaryEntry F W₂.A W₂.a W₂.C W₃.A W₃.a hαβ Sret i j) ∧
    ∃R₂ : ∀p₂ : InteriorAt (g:=R.function) (u:=u) (v:=v) c₂,
      ∀_hk₂ : F.interior.k p₂.val=2,C(upperCarrier F W₂.A,OnePoint OpenCore),
    ∃readβ : ∀p₂ : InteriorAt (g:=R.function) (u:=u) (v:=v) c₂,
      ∀_hk₂ : F.interior.k p₂.val=2,C(SublevelSpace R.function β,OnePoint OpenCore),
    (∀p₂ : InteriorAt (g:=R.function) (u:=u) (v:=v) c₂,
      ∀hk₂ : F.interior.k p₂.val=2,
      ChosenStageRead F W₂.A W₂.a R.data.smooth p₂ hk₂ (R₂ p₂ hk₂) ∧
      readβ p₂ hk₂=(R₂ p₂ hk₂).comp Sret.retract ∧
      BandReadFacts R.data.smooth Rband α β hα hβ hαβ B (c₂-W₂.A.b)
        (R₂ p₂ hk₂) Sret (readβ p₂ hk₂) ∧
      ∃hR : upperSelectedReadSpecification W₂.A.cut W₂.a p₂ hk₂ (R₂ p₂ hk₂),
        R₂ p₂ hk₂=actualUpperSelectedRead W₂.A.cut W₂.a p₂ hk₂ W₂.C.smooth.continuous ∧
        ∀ξ : integralRelativeHomology 2 (transportedLowerCut F W₂.A W₂.a),
          integralRelativeHomologyMap 2 (R₂ p₂ hk₂)
            (chosenRead_maps F W₂.A W₂.a p₂ hk₂ (R₂ p₂ hk₂) hR) ξ=
              (colevelCoordinates F W₂.A W₂.a W₂.C ξ) ⟨.inl p₂,hk₂⟩ • targetGenerator) ∧
    ∃ht : t∈Icc α β,
    let _:=bandLevelChartedSpace Rband R.data.smooth α hα
    let _:=bandLevelChartedSpace Rband R.data.smooth t ht
    ∃Rt : ∀p₂ : InteriorAt (g:=R.function) (u:=u) (v:=v) c₂,
      ∀_hk₂ : F.interior.k p₂.val=2,C(FullLevel U R.function t,OnePoint OpenCore),
    ∀p₂ : InteriorAt (g:=R.function) (u:=u) (v:=v) c₂,
      ∀hk₂ : F.interior.k p₂.val=2,
      (∀x : FullLevel U R.function t,Rt p₂ hk₂ x=
        readβ p₂ hk₂ ⟨x.val,by change R.function x.val≤β;rw [x.property];exact ht.2⟩) ∧
      (∀x : FullLevel U R.function t,Rt p₂ hk₂ x=
        R₂ p₂ hk₂ ⟨((B.maps α hα t ht).symm x).val,
          ((B.maps α hα t ht).symm x).property.le⟩) ∧
      (∀x : FullLevel U R.function α,Rt p₂ hk₂ (B.maps α hα t ht x)=
        R₂ p₂ hk₂ ⟨x.val,x.property.le⟩) ∧
      sameStageRadialBandReadProperty F c₂ η R.data.smooth W₂ p₂ hk₂ (R₂ p₂ hk₂)
        α β Rband hα B t ht (Rt p₂ hk₂) ∧
      ∀p₃ : InteriorAt (g:=R.function) (u:=u) (v:=v) c₃,
        ∀hk₃ : F.interior.k p₃.val=3,
        ∃hσ₃ : R.function p₃.val.val-handleHeight (indexThreeChart (F.interior.D p₃.val) hk₃)∈Icc α β,
          (  let D₃ := indexThreeChart (F.interior.D p₃.val) hk₃
  let oldLevel := R.function p₃.val.val-handleHeight D₃
  let L := transportedCutLower F W₃.A.cut W₃.a
  let _ := bandLevelChartedSpace Rband R.data.smooth oldLevel hσ₃
  let _ := bandLevelChartedSpace Rband R.data.smooth t ht
  ∃Hlower : W₃.A.cut.lowerSet≃ₜtransportedCutLower F W₃.A.cut W₃.a,
    (∀x,(Hlower x).val=W₃.a (W₃.A.cut.lowerCopy x)) ∧
    (∀x,R.function x.val≤c₃-W₃.A.b → (Hlower x).val.val=x.val) ∧
    (∀y,R.function y.val.val≤c₃-W₃.A.b → (Hlower.symm y).val=y.val.val) ∧
    ∃Rtilde : C(transportedCutLower F W₃.A.cut W₃.a,OnePoint OpenCore),
      Rtilde=(readβ p₂ hk₂).comp (⟨Hlower.symm,Hlower.symm.continuous⟩ : C(transportedCutLower F W₃.A.cut W₃.a,W₃.A.cut.lowerSet)) ∧
      (∀x,Rtilde (Hlower x)=(readβ p₂ hk₂) x) ∧
      oldLevel≤c₃-W₃.A.cut.δ ∧
  ∃ K : C(CoreDisk,upperCarrier F W₃.A),
    (∀q, K q=W₃.a (W₃.A.cut.cellCopy ⟨.inl p₃,
      threeCellParameters F p₃ hk₃ (q,closedCellCenter 2)⟩)) ∧
    ∃ hK : MapsTo K coreBoundary L,
    ∃ ℓ : C(W₃.A.cut.lowerSet,L),
      (∀x, (ℓ x).val=W₃.a (W₃.A.cut.lowerCopy x)) ∧
      ∃ n : C(CoreSphere,W₃.A.cut.lowerSet),
        (∀z, (n z).val=(originalAttachingFamily D₃ hσ₃ B t ht z).val) ∧
        (∀z, R.function (n z).val=t) ∧
        ∃ bOld bNative : C(CoreSphere,L),
          (∀z, bOld z=ℓ (oldBoundaryMap F W₃.A.cut p₃ hk₃ z)) ∧
          (∀z, bNative z=ℓ (n z)) ∧
          ∃ radialH : ((singularPairRestriction K hK).comp
            (⟨coreBoundarySphere,coreBoundarySphere.continuous⟩ : C(CoreSphere,coreBoundary))).Homotopy bOld,
            (∀s z, radialH (s,z)=ℓ (actualBoundaryRadialHomotopy F W₃.A.cut p₃ hk₃ (s,z))) ∧
            ∃ hgap : ∀s : unitInterval,gapLevel oldLevel t s∈Icc α β,
            ∃ trajectory : C(unitInterval×CoreSphere,W₃.A.cut.lowerSet),
              (∀z, trajectory (0,z)=oldBoundaryMap F W₃.A.cut p₃ hk₃ z) ∧
              (∀z, trajectory (1,z)=n z) ∧
              (∀s z, (trajectory (s,z)).val=
                B.dynamics.flow (actualAttaching D₃ z).val (gapTime oldLevel t s)) ∧
              (∀s z,
                let _ := bandLevelChartedSpace Rband R.data.smooth (gapLevel oldLevel t s) (hgap s)
                (trajectory (s,z)).val=
                  (B.maps oldLevel hσ₃ (gapLevel oldLevel t s) (hgap s)
                    (attachingSphereAt D₃ (cellBoundary3Sphere.symm z))).val) ∧
              (∀s z, R.function (trajectory (s,z)).val=gapLevel oldLevel t s) ∧
              (∀s z,
                ((trajectory (s,z)).val∈range (bottom (U:Set P)) ↔
                  (actualAttaching D₃ z).val∈range (bottom (U:Set P))) ∧
                ((trajectory (s,z)).val∈range (top (U:Set P)) ↔
                  (actualAttaching D₃ z).val∈range (top (U:Set P)))) ∧
              ∃ transportedH : bOld.Homotopy bNative,
                (∀s z, transportedH (s,z)=ℓ (trajectory (s,z))) ∧
                integralRelativeConnecting 2 L
                  (integralRelativeHomologyMap 3 K hK coreFundamentalClass)=
                  integralSingularHomologyMap 2 bOld integralCanonicalSphereClass ∧
                integralRelativeConnecting 2 L
                  (integralRelativeHomologyMap 3 K hK coreFundamentalClass)=
                  integralSingularHomologyMap 2 bNative integralCanonicalSphereClass
 ∧
                (∀z,bNative z=Hlower (n z)) ∧
                (∀z,(bNative z).val.val=(originalAttachingFamily D₃ hσ₃ B t ht z).val) ∧
                (∀z,Rtilde (bNative z)=(readβ p₂ hk₂) (n z)) ∧
                integralSingularHomologyMap 2 Rtilde
                  (integralRelativeConnecting 2 L
                    (integralRelativeHomologyMap 3 K hK coreFundamentalClass))=
                  integralSingularHomologyMap 2 ((readβ p₂ hk₂).comp n) integralCanonicalSphereClass ∧
                integralSingularHomologyMap 2 Rtilde
                  (integralRelativeConnecting 2 L
                    (integralRelativeHomologyMap 3 K hK coreFundamentalClass))=
                  integralSingularHomologyMap 2
                    ((Rt p₂ hk₂).comp (originalAttachingFamily D₃ hσ₃ B t ht)) integralCanonicalSphereClass ∧
                integralAbsoluteToRelative 2 targetPoint
                  (integralSingularHomologyMap 2
                    ((Rt p₂ hk₂).comp (originalAttachingFamily D₃ hσ₃ B t ht)) integralCanonicalSphereClass)=
                  adjacentBoundaryEntry F W₂.A W₂.a W₂.C W₃.A W₃.a hαβ Sret
                    ⟨.inl p₂,hk₂⟩ ⟨.inl p₃,hk₃⟩ • targetGenerator) ∧
          ∀hOld₂ : R.function p₂.val.val+(handleRadius (indexTwoChart (F.interior.D p₂.val) hk₂))^2/2∈Icc α β,
            (let D₂:=indexTwoChart (F.interior.D p₂.val) hk₂
  let D₃:=indexThreeChart (F.interior.D p₃.val) hk₃
  let _:=bandLevelChartedSpace Rband R.data.smooth (R.function p₃.val.val-handleHeight D₃) hσ₃
  let _:=bandLevelChartedSpace Rband R.data.smooth α hα
  let _:=bandLevelChartedSpace Rband R.data.smooth t ht
  let _ : IsManifold JFour ∞ (FullLevel U R.function α) := actualFullLevel_isManifold U R.function R.data.smooth α
    (bandInteriorRegular Rband α hα) (bandBottomRegular Rband α hα) (bandTopRegular Rband α hα)
  let Q₃:=transportedTubeOpen (B.maps _ hσ₃ α hα) (attachingTubeOpen U R.function D₃)
  let d₃:=bandAttachingTube D₃ hσ₃ B α hα
  let e₃:=normalDiskOnePointSphere (handleRadius D₃) (beltNormalRadius_pos D₃)
  ∀ν : NormalBall (handleRadius D₂),
    ((adjacentBoundaryEntry F W₂.A W₂.a W₂.C W₃.A W₃.a hαβ Sret ⟨.inl p₂,hk₂⟩ ⟨.inl p₃,hk₃⟩)=0 ↔
      tubeIncidenceDegree Q₃ d₃ e₃ (originalParallelBeltFamily D₂ hOld₂ B α hα ν)=0)))

theorem originalMatrixForwardZero_full_expansion :
    originalMatrixForwardZeroTarget ↔ originalMatrixForwardZeroLiteral := Iff.rfl

#print axioms nativeEntryForwardZeroProperty
#print axioms originalMatrixForwardZeroTarget
#print axioms originalMatrixForwardZero_full_expansion
end Poincare4D.ActualOriginalMatrixForwardZero
