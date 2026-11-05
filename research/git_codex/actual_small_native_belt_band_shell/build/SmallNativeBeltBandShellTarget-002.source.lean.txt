import RetainedCocoreFinishMain
import ModelZeroCocoreAxisMain
import OriginalSphereIdentificationConsumer

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualSmallNativeBeltBandShell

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
open ActualModelZeroCocoreAxis NormalTubeParallelTransversality FramedSphereTransport
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
  {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
  {f₀ : P→ℝ} {f₁ : U→ℝ} {u v c ρ : ℝ} {N : Set (CappedCylinder (U:Set P))}

/-- Actual fixed arbitrary SAME-B positive-axis shell and target-level
Homotopy. All shell continuity, original values and source bounds are outputs.
The count-family equality uses its exact normal-zero member only. -/
def smallNativeBeltBandShellProperty
    (F : JointFamily U g f₀ f₁ u v N) (A : JointRoundings F c ρ)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₂ : F.interior.k p.val=2)
    (lo hi : ℝ) (Rband : RegularBand U g lo hi)
    (hα : c+A.b/4∈Icc lo hi)
    (hOld : g p.val.val+(handleRadius (indexTwoChart (F.interior.D p.val) h₂))^2/2∈Icc lo hi)
    (B : SmoothTransportFamily U g hg lo hi Rband) (t : ℝ) (ht : t∈Icc lo hi) : Prop :=
  let D₂ := indexTwoChart (F.interior.D p.val) h₂
  let α := c+A.b/4
  let σ := g p.val.val+(handleRadius D₂)^2/2
  let rSmall := Real.sqrt (2*(A.qI p).ε)
  let radius := fun s : unitInterval => (1-(s:ℝ))*rSmall+(s:ℝ)*handleRadius D₂
  let shell := fun sz : unitInterval×CoreSphere => (F.interior.D p.val).χ
    (recombine (F.interior.hk p.val) 0
      (radius sz.1 • positiveDirection F p h₂ sz.2))
  let _ := bandLevelChartedSpace Rband hg α hα
  let _ := bandLevelChartedSpace Rband hg σ hOld
  let _ := bandLevelChartedSpace Rband hg t ht
  ∃Y : C(unitInterval×CoreSphere,CappedCylinder (U:Set P)),
    (0<rSmall ∧ rSmall<handleRadius D₂) ∧
    (∀s,radius s∈Icc rSmall (handleRadius D₂)) ∧
    (∀sz,Y sz=shell sz) ∧
    (∀sz,nativeModel.IsInteriorPoint (Y sz)) ∧
    ∃hY : ∀sz,g (Y sz)=c+(radius sz.1)^2/2,
    ∃hlevels : ∀s,c+(radius s)^2/2∈Icc lo hi,
    ∃small : C(CoreSphere,FullLevel U g α),
    ∃old : C(CoreSphere,FullLevel U g σ),
      (∀z,(small z).val=(F.interior.D p.val).χ
        (recombine (F.interior.hk p.val) 0 (rSmall • positiveDirection F p h₂ z))) ∧
      (∀z,Y (0,z)=(small z).val) ∧
      (∀z,old z=beltSphereAt D₂ (cellBoundary3Sphere.symm z)) ∧
      (∀z,Y (1,z)=(old z).val) ∧
      ∃fSmall fOld : C(CoreSphere,FullLevel U g t),
        (∀z,fSmall z=B.maps α hα t ht (small z)) ∧
        (∀z,fOld z=bandBeltSphere D₂ hOld B t ht (cellBoundary3Sphere.symm z)) ∧
        (∀z,fOld z=originalParallelBeltFamily D₂ hOld B t ht
          (⟨0,by simpa using beltNormalRadius_pos D₂⟩) z) ∧
        ∃K : fSmall.Homotopy fOld,
          (∀sz,(K sz).val=B.dynamics.flow (Y sz) (g (Y sz)-t)) ∧
          (∀sz,g (K sz).val=t) ∧
          (∀sz,
            let _ := bandLevelChartedSpace Rband hg (c+(radius sz.1)^2/2) (hlevels sz.1)
            (K sz).val=(B.maps (c+(radius sz.1)^2/2) (hlevels sz.1) t ht
              ⟨Y sz,hY sz⟩).val) ∧
          ∀sz,
            ((K sz).val∈range (bottom (U:Set P)) ↔ Y sz∈range (bottom (U:Set P))) ∧
            ((K sz).val∈range (top (U:Set P)) ↔ Y sz∈range (top (U:Set P)))

/-- Legitimate actual band endpoint hypotheses only, supplied by the separate
original refined-adjacent band producer. No shell/map/homotopy success is input. -/
def smallNativeBeltBandShellTarget : Prop :=
  ∀ (P : Type) [TopologicalSpace P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
    (U : Opens P) (g : CappedCylinder (U:Set P)→ℝ)
    (f₀ : P→ℝ) (f₁ : U→ℝ) (u v : ℝ) (N : Set (CappedCylinder (U:Set P)))
    (F : JointFamily U g f₀ f₁ u v N) (c ρ : ℝ) (A : JointRoundings F c ρ)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₂ : F.interior.k p.val=2)
    (lo hi : ℝ) (Rband : RegularBand U g lo hi)
    (hα : c+A.b/4∈Icc lo hi)
    (hOld : g p.val.val+(handleRadius (indexTwoChart (F.interior.D p.val) h₂))^2/2∈Icc lo hi)
    (B : SmoothTransportFamily U g hg lo hi Rband) (t : ℝ) (ht : t∈Icc lo hi),
    smallNativeBeltBandShellProperty F A hg p h₂ lo hi Rband hα hOld B t ht

#print axioms smallNativeBeltBandShellProperty
#print axioms smallNativeBeltBandShellTarget
end Poincare4D.ActualSmallNativeBeltBandShell
