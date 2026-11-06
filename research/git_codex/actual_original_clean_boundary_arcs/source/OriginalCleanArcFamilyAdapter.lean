import OriginalCleanArcFamilyTarget
import RepairedAtCleanCore
import OriginalRepairedSphereFamilyTarget

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualOriginalCleanBoundaryArcs
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (CellBoundary)
open ManifoldRelativeImmersion (IPlane JFour ICoord)
open OriginalRawGenericWhitneyFilling ActualGlobalPlumbingCompatibility
open ActualOriginalSameCapBoundaryFrame (disk)
open ActualOriginalFiniteMixedPlumbing ActualSameGMixedHitContinuation
open ActualExpandedSphereResidualLedger ActualOriginalExpandedSphereLedgerApplication
open ActualOriginalRepairedSphereLedger
open ActualMaskedCapSphereFeet (selectedSphere negParameter)

private theorem selectedCleanArcSphere_of_repaired {X : Type}
    [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap g : ℂ → X) {r R κ : ℝ} {P : IsolatedDoublePointPacket cap disk}
    {G : CompatiblePlumbingData cap disk P} {χ : ℂ → ℝ}
    {c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞} {β : Circle} {δ a b etaOld : ℝ}
    {e : ∀ v : ball (0:ℂ) etaOld, cutIndex cap g r ≃
      MixedPairs (maskedParallel G χ v.val) g sourceDisk (closedBall (0:ℂ) r)}
    {y0 : closedBall (0:ℂ) R} {oX : DifferentialGeometry.ManifoldOrientation JFour X 4}
    {mu : cutIndex cap g r → ℤ}
    (hR : 0 < R)
    (hDiskPairs : {z : closedBall (0:ℂ) R × closedBall (0:ℂ) R |
      z.1 ≠ z.2 ∧ g (z.1:ℂ) = g (z.2:ℂ)}.Finite)
    (hUnitInterior : (y0:ℂ) ∈ ball (0:ℂ) R)
    (hTracked : ∀ v j, (e v j).val.2 ∈ ball (0:ℂ) R)
    (hOld : selectedRepairedSphereProperty cap g P G χ c r R κ β δ a b etaOld e y0 oX mu) :
    selectedCleanArcSphereProperty cap g P G χ c r R κ β δ a b etaOld e y0 oX mu := by
  obtain ⟨eta,heta,hLt,qUnit,qL,qU,E,hUnit,hOut,hNone,hFeet,hQL,hQU,hFinite,hInj,
    etaSign,hEtaSign,hSign,hResidual,sigmaUnit,hSigma,finiteJ,nu,hNu,hNuSign,hInterior,hCommon⟩ := hOld
  let : Fintype (cutIndex cap g r) := finiteJ
  refine ⟨eta,heta,hLt,qUnit,qL,qU,E,hUnit,hOut,hNone,hFeet,hQL,hQU,hFinite,hInj,
    etaSign,hEtaSign,hSign,hResidual,sigmaUnit,hSigma,finiteJ,nu,hNu,hNuSign,hInterior,?_⟩
  intro v
  obtain ⟨hu,hNative,hCoeff,hS,hG,hLabels,hRepair⟩ := hCommon v
  refine ⟨hu,hNative,hCoeff,hS,hG,hLabels,?_⟩
  intro hv hNonzero
  let vi : ball (0:ℂ) eta := ⟨v.val,ball_subset_ball hSign.le v.property⟩
  let viOld : ball (0:ℂ) etaOld := ⟨vi.val,ball_subset_ball hLt.le vi.property⟩
  have hFeetInterior (i : Option (Sum (cutIndex cap g r) (cutIndex cap g r))) :
      ((E vi i).val.2:ℂ) ∈ ball (0:ℂ) R := by
    cases i with
    | none =>
        rw [hNone vi]
        exact hUnitInterior
    | some pair =>
        cases pair with
        | inl j =>
            rw [(hFeet vi j).2.2.2.1]
            exact hTracked viOld j
        | inr j =>
            rw [(hFeet vi j).2.2.2.2.2.1]
            exact hTracked (negParameter viOld) j
  exact actual_repaired_at_clean X (cutIndex cap g r)
    ⟨selectedSphere c G χ κ β δ a b v.val,hS⟩ g R hG (E vi) qUnit y0 hu oX mu sigmaUnit
    hR hDiskPairs hFeetInterior (hRepair hv hNonzero)

/-- The original tracking supplies strict interiority for both residual
hemispheres. The distinguished unit point is supplied separately. -/
theorem protectedCleanArcSphereFamily_of_repaired {X : Type}
    [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap g : ℂ → X) (oX : DifferentialGeometry.ManifoldOrientation JFour X 4)
    {r R : ℝ} {P : IsolatedDoublePointPacket cap disk}
    {G : CompatiblePlumbingData cap disk P}
    {Q : FiniteMixedPlumbingFamily cap g disk (closedBall (0:ℂ) r)}
    {ao : ℝ} {U : Set X} {y0 : closedBall (0:ℂ) R}
    {c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞} {betaMark : ℂ}
    (hR : 0 < R) (hrR : r < R)
    (hDiskPairs : {z : closedBall (0:ℂ) R × closedBall (0:ℂ) R |
      z.1 ≠ z.2 ∧ g (z.1:ℂ) = g (z.2:ℂ)}.Finite)
    (hUnitInterior : (y0:ℂ) ∈ ball (0:ℂ) R)
    (hFamily : protectedRepairedSphereFamilyProperty cap g r R P G Q ao U y0 c betaMark oX) :
    protectedCleanArcSphereFamilyProperty cap g r R P G Q ao U y0 c betaMark oX := by
  intro caller hcaller
  obtain ⟨χ,hχ,hrange,hcompact,hsupport,hone,V,hV,hKV,hzero,eta0,heta0,hetabound,
    hjoint,e,mu,hUnits,hold,hSphere,hExpanded⟩ := hFamily caller hcaller
  have hTracked (v : ball (0:ℂ) eta0) (j : cutIndex cap g r) :
      (e v j).val.2 ∈ ball (0:ℂ) R :=
    closedBall_subset_ball hrR (interior_subset ((hold.2.2.1 v j).2.2.1))
  refine ⟨χ,hχ,hrange,hcompact,hsupport,hone,V,hV,hKV,hzero,eta0,heta0,hetabound,
    hjoint,e,mu,hUnits,hold,hSphere,?_⟩
  intro β hβ
  obtain ⟨sigma,hsigma,hProfile⟩ := hExpanded β hβ
  refine ⟨sigma,hsigma,?_⟩
  intro κ hκ hκsigma hκbounds hκsmall δ hδ hδquarter
  obtain ⟨a,b,hFixed,hSelected⟩ := hProfile κ hκ hκsigma hκbounds hκsmall δ hδ hδquarter
  exact ⟨a,b,hFixed,selectedCleanArcSphere_of_repaired cap g hR hDiskPairs hUnitInterior
    hTracked hSelected⟩

private theorem selectedCleanArcSphere_forget {X : Type}
    [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap g : ℂ → X) {r R κ : ℝ} {P : IsolatedDoublePointPacket cap disk}
    {G : CompatiblePlumbingData cap disk P} {χ : ℂ → ℝ}
    {c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞} {β : Circle} {δ a b etaOld : ℝ}
    {e : ∀ v : ball (0:ℂ) etaOld, cutIndex cap g r ≃
      MixedPairs (maskedParallel G χ v.val) g sourceDisk (closedBall (0:ℂ) r)}
    {y0 : closedBall (0:ℂ) R} {oX : DifferentialGeometry.ManifoldOrientation JFour X 4}
    {mu : cutIndex cap g r → ℤ}
    (h : selectedCleanArcSphereProperty cap g P G χ c r R κ β δ a b etaOld e y0 oX mu) :
    selectedRepairedSphereProperty cap g P G χ c r R κ β δ a b etaOld e y0 oX mu := by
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
  exact actual_repaired_at_clean_forget X (cutIndex cap g r)
    ⟨selectedSphere c G χ κ β δ a b v.val,hS⟩ g R hG (E vi) qUnit y0 hu oX mu sigmaUnit
    (hRepair hv hNonzero)

theorem protectedCleanArcSphereFamily_forget {X : Type}
    [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap g : ℂ → X) {r R : ℝ} {P : IsolatedDoublePointPacket cap disk}
    {G : CompatiblePlumbingData cap disk P}
    {Q : FiniteMixedPlumbingFamily cap g disk (closedBall (0:ℂ) r)}
    {ao : ℝ} {U : Set X} {y0 : closedBall (0:ℂ) R}
    {c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞} {betaMark : ℂ}
    {oX : DifferentialGeometry.ManifoldOrientation JFour X 4}
    (h : protectedCleanArcSphereFamilyProperty cap g r R P G Q ao U y0 c betaMark oX) :
    protectedRepairedSphereFamilyProperty cap g r R P G Q ao U y0 c betaMark oX := by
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
  exact ⟨a,b,hFixed,selectedCleanArcSphere_forget cap g hSelected⟩

end Poincare4D.ActualOriginalCleanBoundaryArcs
#print axioms Poincare4D.ActualOriginalCleanBoundaryArcs.protectedCleanArcSphereFamily_of_repaired
#print axioms Poincare4D.ActualOriginalCleanBoundaryArcs.protectedCleanArcSphereFamily_forget
