import OriginalRepairedSphereFamilyTarget
import RepairedSphereSupplierCore
import SelectedSphereInteriorMain

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualOriginalRepairedSphereLedger
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (CellBoundary)
open ManifoldRelativeImmersion (IPlane JFour ICoord)
open OriginalRawGenericWhitneyFilling ActualGlobalPlumbingCompatibility
open ActualOriginalSameCapBoundaryFrame (disk)
open ActualOriginalFiniteMixedPlumbing ActualSameGMixedHitContinuation
open ActualExpandedSphereResidualLedger ActualOriginalExpandedSphereLedgerApplication
open ActualOriginalResidualGroupLabels
open ActualMaskedCapSphereFeet (selectedSphere)
open ActualFixedSheetTransverseStep (SphereModel)

private theorem selectedRepairedSphere_of_group {X : Type}
    [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap g : ℂ → X) {r R κ : ℝ} {P : IsolatedDoublePointPacket cap disk}
    {G : CompatiblePlumbingData cap disk P} {χ : ℂ → ℝ}
    {c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞} {β : Circle} {δ a b etaOld : ℝ}
    {e : ∀ v : ball (0:ℂ) etaOld, cutIndex cap g r ≃
      MixedPairs (maskedParallel G χ v.val) g sourceDisk (closedBall (0:ℂ) r)}
    {y0 : closedBall (0:ℂ) R} {oX : DifferentialGeometry.ManifoldOrientation JFour X 4}
    {mu : cutIndex cap g r → ℤ}
    (hR : 0<R) (hg : ContMDiff IPlane JFour ∞ g)
    (hgRank : ∀ y ∈ closedBall (0:ℂ) R, Injective (mfderiv IPlane JFour g y))
    (hgInt : ∀ y ∈ closedBall (0:ℂ) R, JFour.IsInteriorPoint (g y))
    (hCapInt : ∀ z : ℂ, JFour.IsInteriorPoint (cap z))
    (hAnnulus : NativeImmersedCap.annulus
      (TorusNeighborhood.collarWidth/2) ⊆ c.source)
    (hκ : 0<κ) (hκR : κ<TorusNeighborhood.collarWidth/2)
    (hFixed : fixedSelectedSphereProperty cap P G χ c κ β δ etaOld a b)
    (hOld : selectedGroupLabelProperty cap g P G χ c r R κ β δ a b etaOld e y0 oX mu) :
    selectedRepairedSphereProperty cap g P G χ c r R κ β δ a b etaOld e y0 oX mu := by
  obtain ⟨eta,heta,hLt,qUnit,qL,qU,E,hUnit,hOut,hNone,hFeet,hQL,hQU,hFinite,hInj,
    etaSign,hEtaSign,hSign,hResidual,sigmaUnit,hSigma,finiteJ,hCommon⟩ := hOld
  let : Fintype (cutIndex cap g r) := finiteJ
  obtain ⟨nu,hNu,hNuSign,hInterior⟩ :=
    ActualSelectedSphereInterior.actual_selected_sphere_interior X cap P G χ c
      κ (TorusNeighborhood.collarWidth/2) β δ etaOld a b etaSign
      hκ hκR hAnnulus hCapInt hFixed hEtaSign (hSign.trans hLt)
  refine ⟨eta,heta,hLt,qUnit,qL,qU,E,hUnit,hOut,hNone,hFeet,hQL,hQU,hFinite,hInj,
    etaSign,hEtaSign,hSign,hResidual,sigmaUnit,hSigma,finiteJ,nu,hNu,hNuSign,hInterior,?_⟩
  intro v
  obtain ⟨hu,hNative,hCoeff,hS,hG,hLabels⟩ := hCommon v
  refine ⟨hu,hNative,hCoeff,hS,hG,hLabels,?_⟩
  intro hv hNonzero
  let vi : ball (0:ℂ) eta := ⟨v.val,ball_subset_ball hSign.le v.property⟩
  have hvOld : v.val ∈ ball (0:ℂ) etaOld :=
    ball_subset_ball (hSign.trans hLt).le v.property
  have hSlice := hFixed.2.2.2.2.2 v.val hvOld
  exact actual_repaired_sphere_supplier X (cutIndex cap g r)
    ⟨selectedSphere c G χ κ β δ a b v.val,hS⟩ hSlice.1 hSlice.2.1
    (hInterior v.val hv) g hg R hR hgRank hgInt hG (E vi) qUnit y0 hu
    (hNone vi) (hInj vi hNonzero) oX mu sigmaUnit hNative hLabels

theorem protectedRepairedSphereFamily_of_group {X : Type}
    [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap g : ℂ → X) (oX : DifferentialGeometry.ManifoldOrientation JFour X 4)
    {r R : ℝ} {P : IsolatedDoublePointPacket cap disk}
    {G : CompatiblePlumbingData cap disk P}
    {Q : FiniteMixedPlumbingFamily cap g disk (closedBall (0:ℂ) r)}
    {ao : ℝ} {U : Set X} {y0 : closedBall (0:ℂ) R}
    {c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞} {betaMark : ℂ}
    (hR : 0<R) (hg : ContMDiff IPlane JFour ∞ g)
    (hgRank : ∀ y ∈ closedBall (0:ℂ) R, Injective (mfderiv IPlane JFour g y))
    (hgInt : ∀ y ∈ closedBall (0:ℂ) R, JFour.IsInteriorPoint (g y))
    (hCapInt : ∀ z : ℂ, JFour.IsInteriorPoint (cap z))
    (hAnnulus : NativeImmersedCap.annulus
      (TorusNeighborhood.collarWidth/2) ⊆ c.source)
    (hFamily : protectedGroupLabelSphereFamilyProperty cap g r R P G Q ao U y0 c betaMark oX) :
    protectedRepairedSphereFamilyProperty cap g r R P G Q ao U y0 c betaMark oX := by
  intro caller hcaller
  obtain ⟨χ,hχ,hrange,hcompact,hsupport,hone,V,hV,hKV,hzero,eta0,heta0,hetabound,
    hjoint,e,mu,hUnits,hold,hSphere,hExpanded⟩ := hFamily caller hcaller
  refine ⟨χ,hχ,hrange,hcompact,hsupport,hone,V,hV,hKV,hzero,eta0,heta0,hetabound,
    hjoint,e,mu,hUnits,hold,hSphere,?_⟩
  intro β hβ
  obtain ⟨sigma,hsigma,hProfile⟩ := hExpanded β hβ
  refine ⟨sigma,hsigma,?_⟩
  intro κ hκ hκsigma hκbounds hκsmall δ hδ hδquarter
  obtain ⟨a,b,hFixed,hSelected⟩ := hProfile κ hκ hκsigma hκbounds hκsmall δ hδ hδquarter
  exact ⟨a,b,hFixed,selectedRepairedSphere_of_group cap g hR hg hgRank hgInt
    hCapInt hAnnulus hκ (lt_min_iff.mp hκbounds).2 hFixed hSelected⟩

private theorem selectedRepairedSphere_forget {X : Type}
    [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap g : ℂ → X) {r R κ : ℝ} {P : IsolatedDoublePointPacket cap disk}
    {G : CompatiblePlumbingData cap disk P} {χ : ℂ → ℝ}
    {c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞} {β : Circle} {δ a b etaOld : ℝ}
    {e : ∀ v : ball (0:ℂ) etaOld, cutIndex cap g r ≃
      MixedPairs (maskedParallel G χ v.val) g sourceDisk (closedBall (0:ℂ) r)}
    {y0 : closedBall (0:ℂ) R} {oX : DifferentialGeometry.ManifoldOrientation JFour X 4}
    {mu : cutIndex cap g r → ℤ}
    (h : selectedRepairedSphereProperty cap g P G χ c r R κ β δ a b etaOld e y0 oX mu) :
    selectedGroupLabelProperty cap g P G χ c r R κ β δ a b etaOld e y0 oX mu := by
  obtain ⟨eta,heta,hLt,qUnit,qL,qU,E,hUnit,hOut,hNone,hFeet,hQL,hQU,hFinite,hInj,
    etaSign,hEtaSign,hSign,hResidual,sigmaUnit,hSigma,finiteJ,
    _nu,_hNu,_hNuSign,_hInterior,hCommon⟩ := h
  refine ⟨eta,heta,hLt,qUnit,qL,qU,E,hUnit,hOut,hNone,hFeet,hQL,hQU,hFinite,hInj,
    etaSign,hEtaSign,hSign,hResidual,sigmaUnit,hSigma,finiteJ,?_⟩
  intro v
  obtain ⟨hu,hNative,hCoeff,hS,hG,hLabels,_hRepair⟩ := hCommon v
  exact ⟨hu,hNative,hCoeff,hS,hG,hLabels⟩

theorem protectedRepairedSphereFamily_forget {X : Type}
    [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap g : ℂ → X) {r R : ℝ} {P : IsolatedDoublePointPacket cap disk}
    {G : CompatiblePlumbingData cap disk P}
    {Q : FiniteMixedPlumbingFamily cap g disk (closedBall (0:ℂ) r)}
    {ao : ℝ} {U : Set X} {y0 : closedBall (0:ℂ) R}
    {c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞} {betaMark : ℂ}
    {oX : DifferentialGeometry.ManifoldOrientation JFour X 4}
    (h : protectedRepairedSphereFamilyProperty cap g r R P G Q ao U y0 c betaMark oX) :
    protectedGroupLabelSphereFamilyProperty cap g r R P G Q ao U y0 c betaMark oX := by
  intro caller hcaller
  obtain ⟨χ,hχ,hrange,hcompact,hsupport,hone,V,hV,hKV,hzero,eta0,heta0,hetabound,
    hjoint,e,mu,hUnits,hold,hSphere,hExpanded⟩ := h caller hcaller
  refine ⟨χ,hχ,hrange,hcompact,hsupport,hone,V,hV,hKV,hzero,eta0,heta0,hetabound,
    hjoint,e,mu,hUnits,hold,hSphere,?_⟩
  intro β hβ
  obtain ⟨sigma,hsigma,hProfile⟩ := hExpanded β hβ
  refine ⟨sigma,hsigma,?_⟩
  intro κ hκ hκsigma hκbounds hκsmall δ hδ hδquarter
  obtain ⟨a,b,hFixed,hSelected⟩ := hProfile κ hκ hκsigma hκbounds hκsmall δ hδ hδquarter
  exact ⟨a,b,hFixed,selectedRepairedSphere_forget cap g hSelected⟩

end Poincare4D.ActualOriginalRepairedSphereLedger
#print axioms Poincare4D.ActualOriginalRepairedSphereLedger.protectedRepairedSphereFamily_of_group
#print axioms Poincare4D.ActualOriginalRepairedSphereLedger.protectedRepairedSphereFamily_forget
