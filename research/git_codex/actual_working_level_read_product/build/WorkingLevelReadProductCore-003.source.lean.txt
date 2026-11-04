import WorkingLevelReadProductTarget
import Mathlib.Topology.Homeomorph.Lemmas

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

omit [T2Space P] in
/-- Real transport of the ENTIRE old read product by SAME B.maps. The
beta-side inverse identity applies to EVERY beta point, so no finite fibre
or finite-read point is lost by restricting attention to a parameter image. -/
theorem workingLevelReadProductProperty_holds
    (F : JointFamily U g f₀ f₁ u v N) (A : JointRoundings F c ρ)
    (a : A.cut.adjunction≃ₜupperCarrier F A)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₂ : F.interior.k p.val=2)
    (readAlpha : C(upperCarrier F A,OnePoint OpenCore))
    (hProduct : upperLevelNormalProductProperty F A a p h₂ readAlpha)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (lo hi : ℝ) (Rband : RegularBand U g lo hi)
    (β : ℝ) (hα : c+A.b/4∈Icc lo hi) (hβ : β∈Icc lo hi) (hαβ : c+A.b/4≤β)
    (B : SmoothTransportFamily U g hg lo hi Rband)
    (S : StrongSublevelRetraction g (c+A.b/4) β hαβ)
    (hS : sameBandRetractionSpecification hg (c+A.b/4) β hα hβ hαβ B S)
    (readBeta : C(SublevelSpace g β,OnePoint OpenCore))
    (hRead : readBeta=readAlpha.comp S.retract) :
    workingLevelReadProductProperty F A a p h₂ hg lo hi Rband β hα hβ B readAlpha readBeta := by
  let α := c+A.b/4
  let _ := bandLevelChartedSpace Rband hg α hα
  let _ := bandLevelChartedSpace Rband hg β hβ
  let D := B.maps α hα β hβ
  let H : FullLevel U g α≃ₜFullLevel U g β := D.toHomeomorph
  have hinverse (y : FullLevel U g β) :
      S.retract ⟨y.val,y.property.le⟩=
        ⟨(H.symm y).val,(H.symm y).property.le⟩ := by
    rcases hS with ⟨_,_,_,_,_,_,_,_,_,h⟩
    exact h y
  have hreadInverse (y : FullLevel U g β) :
      readBeta ⟨y.val,y.property.le⟩=readAlpha (upperLevelInclusion F A (H.symm y)) := by
    calc
      readBeta ⟨y.val,y.property.le⟩=readAlpha (S.retract ⟨y.val,y.property.le⟩) :=
        congrArg (fun R=>R ⟨y.val,y.property.le⟩) hRead
      _=readAlpha (upperLevelInclusion F A (H.symm y)) := congrArg readAlpha (hinverse y)
  obtain ⟨Valpha,Ealpha,hValpha,hPointAlpha,hReadAlpha,hFibresAlpha,hClosedAlpha⟩ := hProduct
  let sourcePoint : C(OpenCore×CoreSphere,FullLevel U g α) :=
    ⟨fun w=>(Ealpha w).val,continuous_subtype_val.comp Ealpha.continuous⟩
  let V : Opens (FullLevel U g β) :=
    ⟨H.symm ⁻¹' (Valpha:Set (FullLevel U g α)),Valpha.isOpen.preimage H.symm.continuous⟩
  let transport : Valpha≃ₜV := H.subtype (fun x=>by
    change x∈Valpha ↔ H.symm (H x)∈Valpha
    rw [H.symm_apply_apply])
  let Ebeta : OpenCore×CoreSphere≃ₜV := Ealpha.trans transport
  have hMaps (w : OpenCore×CoreSphere) : (Ebeta w).val=B.maps α hα β hβ (sourcePoint w) := rfl
  have hFinite (y : FullLevel U g β) : y∈V ↔
      readAlpha (upperLevelInclusion F A (H.symm y))≠OnePoint.infty :=
    Set.ext_iff.mp hValpha (H.symm y)
  have hV : (V:Set (FullLevel U g β))=
      {y : FullLevel U g β | readBeta ⟨y.val,y.property.le⟩≠OnePoint.infty} := by
    ext y
    change y∈V ↔ readBeta ⟨y.val,y.property.le⟩≠OnePoint.infty
    rw [hreadInverse y]
    exact hFinite y
  have hUpper (w : OpenCore×CoreSphere) :
      upperLevelInclusion F A (H.symm (Ebeta w).val)=upperLevelInclusion F A (Ealpha w).val := by
    change upperLevelInclusion F A (H.symm (H (Ealpha w).val))=_
    rw [H.symm_apply_apply]
  have hFirst (w : OpenCore×CoreSphere) :
      readBeta ⟨((Ebeta w).val).val,((Ebeta w).val).property.le⟩=(w.1:OnePoint OpenCore) :=
    (hreadInverse (Ebeta w).val).trans ((congrArg readAlpha (hUpper w)).trans (hReadAlpha w))
  refine ⟨sourcePoint,hPointAlpha,V,Ebeta,hV,hreadInverse,hFinite,hMaps,?_,hFirst,?_,?_⟩
  · intro w
    change (B.maps α hα β hβ (Ealpha w).val).val=_
    rw [B.apply_flow,hPointAlpha w]
  · intro x
    ext y
    constructor
    · intro hy
      have hyAlpha : readAlpha (upperLevelInclusion F A (H.symm y))=(x:OnePoint OpenCore) :=
        (hreadInverse y).symm.trans hy
      obtain ⟨z,hz⟩ := (Set.ext_iff.mp (hFibresAlpha x) (H.symm y)).mp hyAlpha
      refine ⟨z,?_⟩
      change H (Ealpha (x,z)).val=y
      exact (congrArg H hz).trans (H.apply_symm_apply y)
    · rintro ⟨z,rfl⟩
      exact hFirst (x,z)
  · intro x
    exact H.isClosedEmbedding.comp (hClosedAlpha x)

#print axioms workingLevelReadProductProperty_holds
end Poincare4D.ActualWorkingLevelReadProduct
