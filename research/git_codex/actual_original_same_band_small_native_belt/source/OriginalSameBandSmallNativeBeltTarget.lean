import OriginalSameBandReadExtensionMain
import InitialCocoreAxisMain
import ZeroFinishHomotopy
import SmallNativeBeltBandShellTarget
import OriginalBandParallelCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualOriginalSameBandSmallNativeBelt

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
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
  {U : Opens P} {g : CappedCylinder (U : Set P) → ℝ}
  {f₀ : P → ℝ} {f₁ : U → ℝ} {u v c ρ : ℝ}
  {N : Set (CappedCylinder (U : Set P))}

/-- Actual SAME-B comparison of the CURRENT retained-S selected cocore sphere,
its same-angle small original sphere, the counted OLD native belt at normal zero,
and every legitimate old parallel parameter. All maps/Homotopies are outputs. -/
def sameBandSmallNativeBeltProperty
    (F : JointFamily U g f₀ f₁ u v N) (A : JointRoundings F c ρ)
    (a : A.cut.adjunction ≃ₜ ({x : CappedCylinder (U:Set P) | g x≤c+A.b/4} : Set _))
    (S : GeneralComparisonSuspension U (normalizedFamily A) (A.b/200))
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₂ : F.interior.k p.val=2)
    (lo hi : ℝ) (Rband : RegularBand U g lo hi)
    (hα : c+A.b/4∈Icc lo hi)
    (hOld : g p.val.val+(handleRadius (indexTwoChart (F.interior.D p.val) h₂))^2/2∈Icc lo hi)
    (B : SmoothTransportFamily U g hg lo hi Rband) (t : ℝ) (ht : t∈Icc lo hi) : Prop :=
  let D₂ := indexTwoChart (F.interior.D p.val) h₂
  let α := c+A.b/4
  let rSmall := Real.sqrt (2*(A.qI p).ε)
  let radius := fun s : unitInterval => (1-(s:ℝ))*rSmall+(s:ℝ)*handleRadius D₂
  let shell := fun sz : unitInterval×CoreSphere => (F.interior.D p.val).χ
    (recombine (F.interior.hk p.val) 0
      (radius sz.1 • positiveDirection F p h₂ sz.2))
  let current := fun z : CoreSphere => (upperSelectedPoint A.cut a p h₂
    ((⟨0,by simp⟩ : ClosedCell 2),closedPositiveSphere z)).val
  let smallPoint := fun z : CoreSphere => (F.interior.D p.val).χ
    (recombine (F.interior.hk p.val) 0 (rSmall • positiveDirection F p h₂ z))
  let v₀ : NormalBall (handleRadius D₂) := ⟨0,by simpa using beltNormalRadius_pos D₂⟩
  let _ := bandLevelChartedSpace Rband hg α hα
  let _ := bandLevelChartedSpace Rband hg t ht
  ∃γ : C(unitInterval×CoreSphere,CappedCylinder (U:Set P)),
    (∀sz,γ sz=(F.interior.D p.val).χ (recombine (F.interior.hk p.val) 0
      (Real.sqrt ((1-(sz.1:ℝ))*(A.qI p).r^2+2*(sz.1:ℝ)*(A.qI p).ε) •
        positiveDirection F p h₂ sz.2))) ∧
    (∀sz,normalizedFamily A (γ sz,(sz.1:ℝ))=0) ∧
    ∃hcurrent : ∀z,g (current z)=α,
    ∃hfinish : ∀sz : unitInterval×CoreSphere,
      g (S.dynamics.flow (γ sz,(sz.1:ℝ)) (1-(sz.1:ℝ))).1=α,
    ∃fCurrent fSmall fOld : C(CoreSphere,FullLevel U g t),
      (∀z,fCurrent z=B.maps α hα t ht ⟨current z,hcurrent z⟩) ∧
      (∀z,(fSmall z).val=B.dynamics.flow (smallPoint z) (α-t)) ∧
      (∀z,fOld z=bandBeltSphere D₂ hOld B t ht (cellBoundary3Sphere.symm z)) ∧
      (∀z,fOld z=originalParallelBeltFamily D₂ hOld B t ht v₀ z) ∧
      ∃Kfinish : fCurrent.Homotopy fSmall,
        (∀sz,(Kfinish sz).val=(B.maps α hα t ht
          ⟨(S.dynamics.flow (γ sz,(sz.1:ℝ)) (1-(sz.1:ℝ))).1,hfinish sz⟩).val) ∧
        (∀sz,g (Kfinish sz).val=t) ∧
      ∃Kshell : fSmall.Homotopy fOld,
        (∀sz,(Kshell sz).val=B.dynamics.flow (shell sz) (g (shell sz)-t)) ∧
        (∀sz,g (Kshell sz).val=t) ∧
        (∀sz,((Kshell sz).val∈range (bottom (U:Set P)) ↔ shell sz∈range (bottom (U:Set P))) ∧
          ((Kshell sz).val∈range (top (U:Set P)) ↔ shell sz∈range (top (U:Set P)))) ∧
      ∃Ktotal : fCurrent.Homotopy fOld,
        Ktotal=Kfinish.trans Kshell ∧
      ∀ν : NormalBall (handleRadius D₂),
        ∃fν : C(CoreSphere,FullLevel U g t),
          (∀z,fν z=originalParallelBeltFamily D₂ hOld B t ht ν z) ∧
        ∃Kparallel : fOld.Homotopy fν,
          (∀sz,Kparallel sz=originalParallelBeltFamily D₂ hOld B t ht
            (normalInterpolate v₀ ν sz.1) sz.2) ∧
        ∃Kν : fCurrent.Homotopy fν,
          Kν=Ktotal.trans Kparallel

/-- SAME original constructor equations and truthful actual band endpoints;
no successful axis, small/native comparison, Homotopy or coefficient input. -/
def sameBandSmallNativeBeltTarget : Prop :=
  ∀ (P : Type) [TopologicalSpace P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
    (U : Opens P) (g : CappedCylinder (U : Set P) → ℝ)
    (f₀ : P → ℝ) (f₁ : U → ℝ) (u v : ℝ) (N : Set (CappedCylinder (U : Set P)))
    (F : JointFamily U g f₀ f₁ u v N) (c ρ : ℝ) (A : JointRoundings F c ρ)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (S : GeneralComparisonSuspension U (normalizedFamily A) (A.b/200))
    (E : CappedCylinder (U : Set P) ≃ₜ CappedCylinder (U : Set P))
    (_hE : E=S.endpointHomeomorph)
    (e : (A.cut.lowerSet∪range A.cut.allCellMap : Set (CappedCylinder (U : Set P))) ≃ₜ
      ({x : CappedCylinder (U : Set P) | g x≤c+A.b/4} : Set _))
    (_hevalue : ∀x, (e x).val=E (controlledAllStrataPastingHomeomorph A x).val)
    (a : A.cut.adjunction ≃ₜ ({x : CappedCylinder (U : Set P) | g x≤c+A.b/4} : Set _))
    (_ha : ∀z, (a z).val=(e (A.cut.unionHomeomorph hg.continuous z)).val)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₂ : F.interior.k p.val=2)
    (lo hi : ℝ) (Rband : RegularBand U g lo hi)
    (hα : c+A.b/4∈Icc lo hi)
    (hOld : g p.val.val+(handleRadius (indexTwoChart (F.interior.D p.val) h₂))^2/2∈Icc lo hi)
    (B : SmoothTransportFamily U g hg lo hi Rband) (t : ℝ) (ht : t∈Icc lo hi),
    sameBandSmallNativeBeltProperty F A a S hg p h₂ lo hi Rband hα hOld B t ht

def originalSmallNativeBeltTransportTarget : Prop :=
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
          (∀p : InteriorAt (g:=g) (u:=u) (v:=v) c,∀h₂ : F.interior.k p.val=2,
            ∀lo hi : ℝ,∀Rband : RegularBand U g lo hi,
            ∀hα : c+A.b/4∈Icc lo hi,
            ∀hOld : g p.val.val+(handleRadius (indexTwoChart (F.interior.D p.val) h₂))^2/2∈Icc lo hi,
            ∀B : SmoothTransportFamily U g hg lo hi Rband,∀t : ℝ,∀ht : t∈Icc lo hi,
              sameBandSmallNativeBeltProperty F A a S hg p h₂ lo hi Rband hα hOld B t ht) ∧
          (∀p : InteriorAt (g:=g) (u:=u) (v:=v) c,∀h₃ : F.interior.k p.val=3,
            threeCoreConnectingProperty F A.cut a p h₃) ∧
          ∀p : InteriorAt (g:=g) (u:=u) (v:=v) c,∀h₃ : F.interior.k p.val=3,
          ∀lo hi : ℝ,∀R : RegularBand U g lo hi,
          ∀hband : g p.val.val-handleHeight (indexThreeChart (F.interior.D p.val) h₃)∈Icc lo hi,
          ∀B : SmoothTransportFamily U g hg lo hi R,∀t : ℝ,∀ht : t∈Icc lo hi,
            t≤c-A.cut.δ → nativeThreeBoundaryProperty F A.cut a hg p h₃ lo hi R hband B t ht

#print axioms sameBandSmallNativeBeltProperty
#print axioms sameBandSmallNativeBeltTarget
#print axioms originalSmallNativeBeltTransportTarget
end Poincare4D.ActualOriginalSameBandSmallNativeBelt
