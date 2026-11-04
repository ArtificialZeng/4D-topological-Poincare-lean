import UpperLevelNormalProductTarget
import SameBandReadExtensionTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualWorkingLevelReadProduct
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Handle DifferentialGeometry.Topology.Morse
open ProperCobordism ProperJointHandles AllStrataCommonCut ActualJointRoundingContract
open NativeComparisonTransport RegularLevelSmoothTransport
open ActualRegularMiddleLevelSmooth ActualRegularMiddleLevelBoundary
open ActualOriginalUpperSelectedRead ActualOriginalSelectedCellCollapse ActualOriginalTwoHandleCollapse
open ActualOriginalCommonDeepPair ActualOriginalHandleBoundary ActualOriginalUpperLevelNormalProduct
open ActualSameBandReadExtension ActualNativeStageInclusionPi1
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
  {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
  {f₀ : P→ℝ} {f₁ : U→ℝ} {u v c ρ : ℝ}
  {N : Set (CappedCylinder (U:Set P))}

/-- The entire actual finite-read TOP product on the native working beta
level. It retains SAME a/selected parameters, whole read-inverse law on ALL
beta points, unchanged angular source and exact SAME-B physical flow time.
It makes no native smooth tube/belt-radius/source-role identification. -/
def workingLevelReadProductProperty
    (F : JointFamily U g f₀ f₁ u v N) (A : JointRoundings F c ρ)
    (a : A.cut.adjunction≃ₜupperCarrier F A)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₂ : F.interior.k p.val=2)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (lo hi : ℝ) (Rband : RegularBand U g lo hi)
    (β : ℝ) (hα : c+A.b/4∈Icc lo hi) (hβ : β∈Icc lo hi)
    (B : SmoothTransportFamily U g hg lo hi Rband)
    (readAlpha : C(upperCarrier F A,OnePoint OpenCore))
    (readBeta : C(SublevelSpace g β,OnePoint OpenCore)) : Prop :=
  let α := c+A.b/4
  let _ := bandLevelChartedSpace Rband hg α hα
  let _ := bandLevelChartedSpace Rband hg β hβ
  ∃ sourcePoint : C(OpenCore×CoreSphere,FullLevel U g α),
    (∀w,(sourcePoint w).val=
      (upperSelectedPoint A.cut a p h₂ (closedCore w.1,closedPositiveSphere w.2)).val) ∧
    ∃ V : Opens (FullLevel U g β),
    ∃ Ebeta : OpenCore×CoreSphere≃ₜV,
      (V:Set (FullLevel U g β))={y : FullLevel U g β | readBeta ⟨y.val,y.property.le⟩≠OnePoint.infty} ∧
      (∀y : FullLevel U g β,readBeta ⟨y.val,y.property.le⟩=
        readAlpha (upperLevelInclusion F A ((B.maps α hα β hβ).symm y))) ∧
      (∀y : FullLevel U g β,y∈V ↔
        readAlpha (upperLevelInclusion F A ((B.maps α hα β hβ).symm y))≠OnePoint.infty) ∧
      (∀w,(Ebeta w).val=B.maps α hα β hβ (sourcePoint w)) ∧
      (∀w,((Ebeta w).val).val=
        B.dynamics.flow
          (upperSelectedPoint A.cut a p h₂ (closedCore w.1,closedPositiveSphere w.2)).val (α-β)) ∧
      (∀w,readBeta ⟨((Ebeta w).val).val,((Ebeta w).val).property.le⟩=(w.1:OnePoint OpenCore)) ∧
      (∀x : OpenCore,{y : FullLevel U g β |
        readBeta ⟨y.val,y.property.le⟩=(x:OnePoint OpenCore)}=
        range (fun z : CoreSphere=>(Ebeta (x,z)).val)) ∧
      ∀x : OpenCore,IsClosedEmbedding (fun z : CoreSphere=>(Ebeta (x,z)).val)

/-- Generic real previous outputs are input: actual SAME-R source product,
actual SAME-B strong deformation and the particular exact extended read.
No desired beta product, finite-locus/fibre identity, coefficient or native
smooth belt/radius/role identification is assumed. Zero gap is permitted. -/
def workingLevelReadProductTarget : Prop :=
  ∀ (P : Type) [TopologicalSpace P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
    (U : Opens P) (g : CappedCylinder (U:Set P)→ℝ)
    (f₀ : P→ℝ) (f₁ : U→ℝ) (u v c ρ : ℝ)
    (N : Set (CappedCylinder (U:Set P)))
    (F : JointFamily U g f₀ f₁ u v N) (A : JointRoundings F c ρ)
    (a : A.cut.adjunction≃ₜupperCarrier F A)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₂ : F.interior.k p.val=2)
    (readAlpha : C(upperCarrier F A,OnePoint OpenCore))
    (_hProduct : upperLevelNormalProductProperty F A a p h₂ readAlpha)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (lo hi : ℝ) (Rband : RegularBand U g lo hi)
    (β : ℝ) (hα : c+A.b/4∈Icc lo hi) (hβ : β∈Icc lo hi) (hαβ : c+A.b/4≤β)
    (B : SmoothTransportFamily U g hg lo hi Rband)
    (S : StrongSublevelRetraction g (c+A.b/4) β hαβ)
    (_hS : sameBandRetractionSpecification hg (c+A.b/4) β hα hβ hαβ B S)
    (readBeta : C(SublevelSpace g β,OnePoint OpenCore))
    (_hRead : readBeta=readAlpha.comp S.retract),
    workingLevelReadProductProperty F A a p h₂ hg lo hi Rband β hα hβ B readAlpha readBeta

#print axioms workingLevelReadProductProperty
#print axioms workingLevelReadProductTarget
end Poincare4D.ActualWorkingLevelReadProduct
