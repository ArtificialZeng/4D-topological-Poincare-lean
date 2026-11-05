import UniformChosenColevelCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualUniformChosenColevelCoordinates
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

/-- Entire frozen original uniform chosen colevel coordinates target. -/
theorem actual_uniform_chosen_colevel_coordinates : uniformChosenColevelCoordinatesTarget :=
  uniformChosenColevelCoordinatesTarget_holds

/-- Full literal, including every old band/row/native/radial field inline. -/
theorem actual_uniform_chosen_colevel_coordinates_literal :
∀ (P : Type) [TopologicalSpace P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
    (U : Opens P) (g : CappedCylinder (U:Set P)→ℝ) (f₀ : P→ℝ) (f₁ : U→ℝ)
    (A₀ : OriginalMorseData U g f₀ f₁)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (u v : ℝ) (N : Set (CappedCylinder (U:Set P)))
    (F₀ : JointFamily U g f₀ f₁ u v N)
    (_hends : RegularEndpoints (U:=U) (g:=g) (f₀:=f₀) (f₁:=f₁) (u:=u) (v:=v)),
    let F:=refinedJointFamily A₀ F₀
    ∀i j : valueIndex F,i.val+1=j.val →
    let c₂:=value F i
    let c₃:=value F j
    let η:=(c₃-c₂)/8
    ∃W₂ : StageWitness F c₂ η hg,∃W₃ : StageWitness F c₃ η hg,
    let α:=c₂+W₂.A.b/4
    let β:=c₃-W₃.A.cut.δ
    ∃Rband : RegularBand U g α β,
    ∃B : SmoothTransportFamily U g hg α β Rband,
    (let α:=c₂+W₂.A.b/4
  let β:=c₃-W₃.A.cut.δ
  let t:=(c₂+c₃)/2
  c₂<α ∧ α<t ∧ t<β ∧ β<c₃ ∧
  α∈Icc α β ∧ β∈Icc α β ∧ t∈Icc α β ∧ t<c₃-W₃.A.b ∧
  (∀p₂ : InteriorAt (g:=g) (u:=u) (v:=v) c₂,
    ∀hk₂ : F.interior.k p₂.val=2,
    let σ₂:=g p₂.val.val+(handleRadius (indexTwoChart (F.interior.D p₂.val) hk₂))^2/2
    α<σ₂ ∧ σ₂<t ∧ σ₂∈Icc α β) ∧
  ∀p₃ : InteriorAt (g:=g) (u:=u) (v:=v) c₃,
    ∀hk₃ : F.interior.k p₃.val=3,
    let σ₃:=g p₃.val.val-handleHeight (indexThreeChart (F.interior.D p₃.val) hk₃)
    t<σ₃ ∧ σ₃<β ∧ σ₃∈Icc α β) ∧
      (let α:=c₂+W₂.A.b/4
  let β:=c₃-W₃.A.cut.δ
  let t:=(c₂+c₃)/2
  ∃hα : α∈Icc α β,∃hβ : β∈Icc α β,∃hαβ : α≤β,
  ∃Sret : StrongSublevelRetraction g α β hαβ,
    Sret=actualSameBandRetraction hg α β hα hβ hαβ B ∧
    sameBandRetractionSpecification hg α β hα hβ hαβ B Sret ∧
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
          nativeThreeWorkingReadProperty F W₃.A W₃.a hg p₃ hk₃ α β Rband hσ₃
            B t ht (readβ p₂ hk₂) (Rt p₂ hk₂)) := actual_uniform_chosen_colevel_coordinates

/-- Exact old original target, preserving all chosen witnesses. -/
theorem actual_uniform_chosen_colevel_coordinates_forget : uniformNativeRadialReadTarget :=
  uniformChosenColevelCoordinatesTarget_forget actual_uniform_chosen_colevel_coordinates

#print axioms actual_uniform_chosen_colevel_coordinates
#print axioms actual_uniform_chosen_colevel_coordinates_literal
#print axioms actual_uniform_chosen_colevel_coordinates_forget
end Poincare4D.ActualUniformChosenColevelCoordinates
