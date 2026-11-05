import RetainedCocoreFinishCore
import ModelZeroCocoreAxisMain

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualRetainedCocoreFinishHomotopy

open DifferentialGeometry.Topology DifferentialGeometry.Topology.Handle DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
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
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- Both geometric axis and its zero law are supplied by the actual original
model producer, not passed as desired outcomes to this exact generic raw. -/
theorem actual_retained_cocore_finish : retainedCocoreFinishTarget := by
  intro P _ _ _ _ U g f₀ f₁ u v N F c ρ A hg S E hE e hevalue a ha p h₂
  exact retainedSphereFinish_of_model F A hg S E hE e hevalue a ha p h₂
    (ActualModelZeroCocoreAxis.actual_model_zero_cocore_axis
      P U g f₀ f₁ u v N F c ρ A hg p h₂)

/-- Full original consumer: SAME witnesses and every old field retained;
only the new complete index-two sphere homotopy field is appended. -/
theorem actual_original_retained_cocore_finish : originalRetainedSphereFinishTarget := by
  intro P _ _ _ _ U g f₀ f₁ u v N F hends c hc η hη hg hsub hbottom htop
  obtain ⟨ρ,hρ,hρη,A,S,E,hE,e,hevalue,hefix,heifix,heends,heiends,hdeep,
    a,ha,halower,halowerdeep,hacell,haends,hreg,hcommon,C,hnorm,htrace,
    hcanonical,hreads,hthree,hnative⟩ :=
    ActualOriginalSameBandReadExtension.actual_original_same_band_read_extension
      P U g f₀ f₁ u v N F hends c hc η hη hg hsub hbottom htop
  refine ⟨ρ,hρ,hρη,A,S,E,hE,e,hevalue,hefix,heifix,heends,heiends,hdeep,
    a,ha,halower,halowerdeep,hacell,haends,hreg,hcommon,C,hnorm,htrace,
    hcanonical,hreads,?_,hthree,hnative⟩
  intro p h₂
  exact actual_retained_cocore_finish P U g f₀ f₁ u v N F c ρ A hg.continuous
    S E hE e hevalue a ha p h₂

#print axioms actual_retained_cocore_finish
#print axioms actual_original_retained_cocore_finish


/-- Complete expanded literal consumer, original inputs retained. -/
theorem actual_retained_cocore_finish_literal :
∀ (P : Type) [TopologicalSpace P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
    (U : Opens P) (g : CappedCylinder (U : Set P) → ℝ)
    (f₀ : P → ℝ) (f₁ : U → ℝ) (u v : ℝ) (N : Set (CappedCylinder (U : Set P)))
    (F : JointFamily U g f₀ f₁ u v N) (c ρ : ℝ) (A : JointRoundings F c ρ)
    (hg : Continuous g)
    (S : GeneralComparisonSuspension U (normalizedFamily A) (A.b/200))
    (E : CappedCylinder (U : Set P) ≃ₜ CappedCylinder (U : Set P))
    (_hE : E=S.endpointHomeomorph)
    (e : (A.cut.lowerSet∪range A.cut.allCellMap : Set (CappedCylinder (U : Set P))) ≃ₜ
      ({x : CappedCylinder (U : Set P) | g x≤c+A.b/4} : Set _))
    (_hevalue : ∀x, (e x).val=E (controlledAllStrataPastingHomeomorph A x).val)
    (a : A.cut.adjunction ≃ₜ ({x : CappedCylinder (U : Set P) | g x≤c+A.b/4} : Set _))
    (_ha : ∀z, (a z).val=(e (A.cut.unionHomeomorph hg z)).val)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₂ : F.interior.k p.val=2),
    retainedSphereFinishProperty F A a S p h₂ :=
  actual_retained_cocore_finish

#print axioms actual_retained_cocore_finish_literal

/-- Complete expanded literal consumer, original inputs retained. -/
theorem actual_original_retained_cocore_finish_literal :
∀ (P : Type) [TopologicalSpace P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
    (U : Opens P) (g : CappedCylinder (U:Set P)→ℝ) (f₀ : P→ℝ) (f₁ : U→ℝ)
    (u v : ℝ) (N : Set (CappedCylinder (U:Set P)))
    (F : JointFamily U g f₀ f₁ u v N)
    (_hends : RegularEndpoints (U:=U) (g:=g) (f₀:=f₀) (f₁:=f₁) (u:=u) (v:=v))
    (c : ℝ) (_hc : c∈allCriticalValues F) (η : ℝ) (_hη : 0<η)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (_hsub : ∀d : ℝ, IsCompact {x : CappedCylinder (U:Set P) | g x≤d})
    (_hbottom : ∀x : P, g (bottom (U:Set P) x)=f₀ x)
    (_htop : ∀x : U, g (top (U:Set P) x)=f₁ x),
∃ρ : ℝ, 0<ρ ∧ ρ≤η ∧ ∃A : JointRoundings F c ρ,
      ∃S : GeneralComparisonSuspension U (normalizedFamily A) (A.b/200),
      ∃E : CappedCylinder (U:Set P)≃ₜCappedCylinder (U:Set P),
        E=S.endpointHomeomorph ∧
      ∃e : (A.cut.lowerSet∪range A.cut.allCellMap : Set (CappedCylinder (U:Set P))) ≃ₜ
        ({x : CappedCylinder (U:Set P) | g x≤c+A.b/4} : Set _),
        (∀x, (e x).val=E (controlledAllStrataPastingHomeomorph A x).val) ∧
        (∀x, g x.val≤c-A.b → (e x).val=x.val) ∧
        (∀y, g y.val≤c-A.b → (e.symm y).val=y.val) ∧
        (∀x, ((e x).val∈range (bottom (U:Set P)) ↔ x.val∈range (bottom (U:Set P))) ∧
          ((e x).val∈range (top (U:Set P)) ↔ x.val∈range (top (U:Set P)))) ∧
        (∀y, ((e.symm y).val∈range (bottom (U:Set P)) ↔ y.val∈range (bottom (U:Set P))) ∧
          ((e.symm y).val∈range (top (U:Set P)) ↔ y.val∈range (top (U:Set P)))) ∧
        (∀x, g x≤c-A.b → E x=x ∧ E.symm x=x) ∧
        ∃a : A.cut.adjunction≃ₜ({x : CappedCylinder (U:Set P) | g x≤c+A.b/4} : Set _),
          (∀z, (a z).val=(e (A.cut.unionHomeomorph hg.continuous z)).val) ∧
          (∀x : A.cut.lowerSet, (a (A.cut.lowerCopy x)).val=
            (e ⟨x.val,Or.inl x.property⟩).val) ∧
          (∀x : A.cut.lowerSet, g x.val≤c-A.b → (a (A.cut.lowerCopy x)).val=x.val) ∧
          (∀q : A.cut.cells, (a (A.cut.cellCopy q)).val=
            (e ⟨A.cut.allCellMap q,Or.inr ⟨q,rfl⟩⟩).val) ∧
          (∀z, ((a z).val∈range (bottom (U:Set P)) ↔
            (∃x : A.cut.lowerSet, x.val∈range (bottom (U:Set P)) ∧ z=A.cut.lowerCopy x) ∨
            (∃q : A.cut.cells, A.cut.allCellMap q∈range (bottom (U:Set P)) ∧ z=A.cut.cellCopy q)) ∧
            ((a z).val∈range (top (U:Set P)) ↔
            (∃x : A.cut.lowerSet, x.val∈range (top (U:Set P)) ∧ z=A.cut.lowerCopy x) ∨
            (∃q : A.cut.cells, A.cut.allCellMap q∈range (top (U:Set P)) ∧ z=A.cut.cellCopy q))) ∧
          lowerBandRegularity F A ∧
          commonDeepPairProperty F A a ∧
          ∃C : ReadGeometry F A a,normalizedReadFamilyProperty F A a C ∧
          constructedCellLevelTraceProperty F A a ∧
          (∀p : InteriorAt (g:=g) (u:=u) (v:=v) c,∀h₂ : F.interior.k p.val=2,
            upperLevelNormalProductProperty F A a p h₂
              (actualUpperSelectedRead A.cut a p h₂ hg.continuous)) ∧
          (∀p : InteriorAt (g:=g) (u:=u) (v:=v) c,∀h₂ : F.interior.k p.val=2,
            ∃R : C(({x : CappedCylinder (U:Set P) | g x≤c+A.b/4}:Set _),OnePoint OpenCore),
              upperSelectedReadSpecification A.cut a p h₂ R ∧
              (∀y,g y.val≤c-A.b → R y=OnePoint.infty) ∧
              upperLevelNormalProductProperty F A a p h₂ R ∧
              ∀lo hi : ℝ,∀Rband : RegularBand U g lo hi,
              ∀β : ℝ,∀hα : c+A.b/4∈Icc lo hi,∀hβ : β∈Icc lo hi,
              ∀hαβ : c+A.b/4≤β,∀B : SmoothTransportFamily U g hg lo hi Rband,
                sameBandReadExtensionProperty hg (c+A.b/4) β hα hβ hαβ B (c-A.b) R) ∧
          (∀p : InteriorAt (g:=g) (u:=u) (v:=v) c,∀h₂ : F.interior.k p.val=2,
            retainedSphereFinishProperty F A a S p h₂) ∧
          (∀p : InteriorAt (g:=g) (u:=u) (v:=v) c,∀h₃ : F.interior.k p.val=3,
            threeCoreConnectingProperty F A.cut a p h₃) ∧
          ∀p : InteriorAt (g:=g) (u:=u) (v:=v) c,∀h₃ : F.interior.k p.val=3,
          ∀lo hi : ℝ,∀R : RegularBand U g lo hi,
          ∀hband : g p.val.val-handleHeight (indexThreeChart (F.interior.D p.val) h₃)∈Icc lo hi,
          ∀B : SmoothTransportFamily U g hg lo hi R,∀t : ℝ,∀ht : t∈Icc lo hi,
            t≤c-A.cut.δ → nativeThreeBoundaryProperty F A.cut a hg p h₃ lo hi R hband B t ht :=
  actual_original_retained_cocore_finish

#print axioms actual_original_retained_cocore_finish_literal

end Poincare4D.ActualRetainedCocoreFinishHomotopy
