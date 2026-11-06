import OriginalWhitneyThickenedSelectedTarget
import OriginalWhitneyThickenedAtCore

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualOriginalWhitneyThickenedFamily
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (CellBoundary)
open ManifoldRelativeImmersion (IPlane JFour ICoord)
open OriginalRawGenericWhitneyFilling ActualGlobalPlumbingCompatibility
open ActualOriginalSameCapBoundaryFrame (disk)
open ActualOriginalFiniteMixedPlumbing ActualSameGMixedHitContinuation
open ActualExpandedSphereResidualLedger ActualOriginalExpandedSphereLedgerApplication
open ActualOriginalSignedWhitneyCorners
open ActualMaskedCapSphereFeet (selectedSphere negParameter)


open ActualFixedSheetTransverseStep (SphereModel)
open ActualNativeChartGlobalSignBridge (orientedSpherePlaneCoefficient)

private theorem selectedThickenedCornerSphere_forget {X : Type}
    [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap g : ℂ → X) {r R κ : ℝ} {P : IsolatedDoublePointPacket cap disk}
    {G : CompatiblePlumbingData cap disk P} {χ : ℂ → ℝ}
    {c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞} {β : Circle} {δ a b etaOld : ℝ}
    {e : ∀ v : ball (0:ℂ) etaOld, cutIndex cap g r ≃
      MixedPairs (maskedParallel G χ v.val) g sourceDisk (closedBall (0:ℂ) r)}
    {y0 : closedBall (0:ℂ) R} {oX : DifferentialGeometry.ManifoldOrientation JFour X 4}
    {mu : cutIndex cap g r → ℤ}
    (h : selectedThickenedCornerSphereProperty cap g P G χ c r R κ β δ a b etaOld e y0 oX mu) :
    selectedSignedCornerSphereProperty cap g P G χ c r R κ β δ a b etaOld e y0 oX mu := by
  obtain ⟨eta,heta,hLt,qUnit,qL,qU,E,hUnit,hOut,hNone,hFeet,hQL,hQU,hFinite,hInj,
    etaSign,hEtaSign,hSign,hResidual,sigmaUnit,hSigma,finiteJ,nu,hNu,hNuSign,hInterior,hCommon⟩ := h
  let : Fintype (cutIndex cap g r) := finiteJ
  refine ⟨eta,heta,hLt,qUnit,qL,qU,E,hUnit,hOut,hNone,hFeet,hQL,hQU,hFinite,hInj,
    etaSign,hEtaSign,hSign,hResidual,sigmaUnit,hSigma,finiteJ,nu,hNu,hNuSign,hInterior,?_⟩
  intro v
  obtain ⟨hu,hNative,hCoeff,hS,hG,hLabels,hRepair⟩ := hCommon v
  refine ⟨hu,hNative,hCoeff,hS,hG,hLabels,?_⟩
  intro hv hNonzero
  let vi : ball (0:ℂ) eta := ⟨v.val,ball_subset_ball hSign.le v.property⟩
  exact actual_original_thickened_corners_at_forget
    ⟨selectedSphere c G χ κ β δ a b v.val,hS⟩ g R hG (E vi) qUnit y0 hu oX mu sigmaUnit
    (hRepair hv hNonzero)

theorem protectedThickenedCornerSphereFamily_forget {X : Type}
    [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap g : ℂ → X) {r R : ℝ} {P : IsolatedDoublePointPacket cap disk}
    {G : CompatiblePlumbingData cap disk P}
    {Q : FiniteMixedPlumbingFamily cap g disk (closedBall (0:ℂ) r)}
    {ao : ℝ} {U : Set X} {y0 : closedBall (0:ℂ) R}
    {c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞} {betaMark : ℂ}
    {oX : DifferentialGeometry.ManifoldOrientation JFour X 4}
    (h : protectedThickenedCornerSphereFamilyProperty cap g r R P G Q ao U y0 c betaMark oX) :
    protectedSignedCornerSphereFamilyProperty cap g r R P G Q ao U y0 c betaMark oX := by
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
  exact ⟨a,b,hFixed,selectedThickenedCornerSphere_forget cap g hSelected⟩

end Poincare4D.ActualOriginalWhitneyThickenedFamily
#print axioms Poincare4D.ActualOriginalWhitneyThickenedFamily.protectedThickenedCornerSphereFamily_forget
