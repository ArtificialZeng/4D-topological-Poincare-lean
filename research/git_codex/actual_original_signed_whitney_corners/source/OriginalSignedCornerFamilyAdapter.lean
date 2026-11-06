import OriginalSignedCornerFamilyTarget
import OriginalSignedCornerAtCore
import OriginalMatchedCircleFamilyTarget

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualOriginalSignedWhitneyCorners
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (CellBoundary)
open ManifoldRelativeImmersion (IPlane JFour ICoord)
open OriginalRawGenericWhitneyFilling ActualGlobalPlumbingCompatibility
open ActualOriginalSameCapBoundaryFrame (disk)
open ActualOriginalFiniteMixedPlumbing ActualSameGMixedHitContinuation
open ActualExpandedSphereResidualLedger ActualOriginalExpandedSphereLedgerApplication
open ActualOriginalMatchedWhitneyCircle
open ActualMaskedCapSphereFeet (selectedSphere negParameter)

open ActualNativeChartGlobalSignBridge (orientedSpherePlaneCoefficient)

private theorem same_native_coefficient {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (oX : DifferentialGeometry.ManifoldOrientation JFour X 4)
    (S : CellBoundary 3 → X) (g : ℂ → X)
    {p p' : CellBoundary 3} {y y' : ℂ}
    (hp : p = p') (hy : y = y') (h : S p = g y) (h' : S p' = g y')
    (u w : EuclideanSpace ℝ (Fin 2)) :
    orientedSpherePlaneCoefficient oX S g p y h u w =
      orientedSpherePlaneCoefficient oX S g p' y' h' u w := by
  cases hp
  cases hy
  rfl

private theorem selectedSignedCornerSphere_of_matched {X : Type}
    [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap g : ℂ → X) {r R κ : ℝ} {P : IsolatedDoublePointPacket cap disk}
    {G : CompatiblePlumbingData cap disk P} {χ : ℂ → ℝ}
    {c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞} {β : Circle} {δ a b etaOld : ℝ}
    {e : ∀ v : ball (0:ℂ) etaOld, cutIndex cap g r ≃
      MixedPairs (maskedParallel G χ v.val) g sourceDisk (closedBall (0:ℂ) r)}
    {y0 : closedBall (0:ℂ) R} {oX : DifferentialGeometry.ManifoldOrientation JFour X 4}
    {mu : cutIndex cap g r → ℤ}
    (hSmoothG : ContMDiff IPlane JFour ∞ g)
    (hMu : ∀ k, mu k = 1 ∨ mu k = -1)
    (hOld : selectedMatchedCircleSphereProperty cap g P G χ c r R κ β δ a b etaOld e y0 oX mu) :
    selectedSignedCornerSphereProperty cap g P G χ c r R κ β δ a b etaOld e y0 oX mu := by
  obtain ⟨eta,heta,hLt,qUnit,qL,qU,E,hUnit,hOut,hNone,hFeet,hQL,hQU,hFinite,hInj,
    etaSign,hEtaSign,hSign,hSigns,sigmaUnit,hSigma,finiteJ,nu,hNu,hNuSign,hInterior,hCommon⟩ := hOld
  let : Fintype (cutIndex cap g r) := finiteJ
  refine ⟨eta,heta,hLt,qUnit,qL,qU,E,hUnit,hOut,hNone,hFeet,hQL,hQU,hFinite,hInj,
    etaSign,hEtaSign,hSign,hSigns,sigmaUnit,hSigma,finiteJ,nu,hNu,hNuSign,hInterior,?_⟩
  intro v
  obtain ⟨hu,hNative,hCoeff,hS,hG,hLabels,hRepair⟩ := hCommon v
  refine ⟨hu,hNative,hCoeff,hS,hG,hLabels,?_⟩
  intro hv hNonzero
  let vi : ball (0:ℂ) eta := ⟨v.val,ball_subset_ball hSign.le v.property⟩
  refine actual_original_signed_corners_at X (cutIndex cap g r)
    ⟨selectedSphere c G χ κ β δ a b v.val,hS⟩ g R hG (E vi) qUnit y0 hu oX mu sigmaUnit
    hSmoothG hMu ?_ ?_ (hRepair hv hNonzero)
  · intro k u w i hFrame
    dsimp only [i] at hFrame ⊢
    obtain ⟨_,_,hp,hy,_,_,_⟩ := hFeet vi k
    obtain ⟨hL,_,hLower,_⟩ := hSigns v k
    exact (same_native_coefficient oX _ g hp hy _ hL u w).trans
      (hLower u w (hp ▸ hFrame))
  · intro k u w i hFrame
    dsimp only [i] at hFrame ⊢
    obtain ⟨_,_,_,_,hp,hy,_⟩ := hFeet vi k
    obtain ⟨_,hU,_,hUpper⟩ := hSigns v k
    exact (same_native_coefficient oX _ g hp hy _ hU u w).trans
      (hUpper u w (hp ▸ hFrame))

/-- The actual protected family supplies both original nonzero signs on its same feet. -/
theorem protectedSignedCornerSphereFamily_of_matched {X : Type}
    [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap g : ℂ → X) (oX : DifferentialGeometry.ManifoldOrientation JFour X 4)
    {r R : ℝ} {P : IsolatedDoublePointPacket cap disk}
    {G : CompatiblePlumbingData cap disk P}
    {Q : FiniteMixedPlumbingFamily cap g disk (closedBall (0:ℂ) r)}
    {ao : ℝ} {U : Set X} {y0 : closedBall (0:ℂ) R}
    {c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞} {betaMark : ℂ}
    (hSmoothG : ContMDiff IPlane JFour ∞ g)
    (hFamily : protectedMatchedCircleSphereFamilyProperty cap g r R P G Q ao U y0 c betaMark oX) :
    protectedSignedCornerSphereFamilyProperty cap g r R P G Q ao U y0 c betaMark oX := by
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
  exact ⟨a,b,hFixed,selectedSignedCornerSphere_of_matched cap g hSmoothG hUnits hSelected⟩

end Poincare4D.ActualOriginalSignedWhitneyCorners
#print axioms Poincare4D.ActualOriginalSignedWhitneyCorners.protectedSignedCornerSphereFamily_of_matched
