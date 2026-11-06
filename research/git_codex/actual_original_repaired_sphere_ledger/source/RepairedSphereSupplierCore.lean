import RepairedSphereSupplierLiteral
import RepairedSphereIncidenceCore
import RepairedWhiskerCore
import RepairedNativeUnitCore

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalRepairedSphereLedger

open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (CellBoundary)
open ManifoldRelativeImmersion (IPlane JFour)
open ActualFixedSheetTransverseStep (SphereModel NativeMixedSurjectiveOn)
open ActualOriginalResidualGroupLabels
  (cellBoundaryThree_simplyConnected selectedResidualWhiskerClause)

theorem actual_repaired_sphere_supplier : repairedSphereSupplierTarget := by
  intro X J _ _ _ _ _ S hS hRank hInt g hgSmooth R hR hgRank hgInt
    hg E qUnit y0 hu hNone hPhys oX mu sigmaUnit
  dsimp only
  intro hNative hOldClause
  let : SimplyConnectedSpace (CellBoundary 3) := cellBoundaryThree_simplyConnected
  let : ContractibleSpace (closedBall (0:ℂ) R) :=
    (convex_closedBall (0:ℂ) R).contractibleSpace ⟨0,mem_closedBall_self hR.le⟩
  let f : C(closedBall (0:ℂ) R,X) := ⟨fun y => g y.val,hg⟩
  change selectedResidualWhiskerClause S f E qUnit y0 hu mu sigmaUnit at hOldClause
  obtain ⟨Snew,hSnew,hRankNew,hIntNew,hSelf,hPairs,H,hEnds,V,hOpen,hFeet,
      _,hFixed,hTimeInt,hAllHits⟩ :=
    ActualSelectedSphereRelativeSelfCleaning.selectedSphereRelativeSelfCleaning_full_target
      X (Option (Sum J J)) S hS hRank hInt g hgSmooth R hgRank hgInt E hPhys none
  let S' : C(CellBoundary 3,X) := ⟨Snew,hSnew.continuous⟩
  have hUnitFoot : (E none).val.1 = qUnit := congrArg Prod.fst hNone
  have hUnitV : qUnit ∈ V := hUnitFoot ▸ hFeet none
  have hu' : S' qUnit = g (y0:ℂ) :=
    (hEnds qUnit).2.symm.trans ((hFixed 1 qUnit hUnitV).trans hu)
  obtain ⟨E',hValues,hImages,hInjNew,hGerm,hDeriv,hCoeff⟩ :=
    actual_repaired_sphere_incidence X (Option (Sum J J)) S S' g R E hPhys
      H hEnds hAllHits V hOpen hFeet hFixed
  have hNativeNew := actual_repaired_native_unit X S S' g qUnit (y0:ℂ)
    (hGerm qUnit hUnitV) hNative
  have hCarry := actual_repaired_whisker (CellBoundary 3) (closedBall (0:ℂ) R) X
    (Option (Sum J J)) S S' f E E' hValues qUnit y0 hu hu' H hEnds
    (fun t => hFixed t qUnit hUnitV) (fun t i => hFixed t _ (hFeet i))
  have hNewClause : selectedResidualWhiskerClause S' f E' qUnit y0 hu' mu sigmaUnit := by
    obtain ⟨L,hRealizes,hUnitLabel,hPairsLabel,hSum⟩ := hOldClause
    exact ⟨L,hCarry L hRealizes,hUnitLabel,hPairsLabel,hSum⟩
  exact ⟨S',hSnew,hRankNew,hIntNew,hSelf,hPairs,H,hEnds,V,hOpen,hFeet,hUnitV,hFixed,
    hTimeInt,hAllHits,E',hValues,(hValues none).trans hNone,hImages,hInjNew,hGerm,
    hDeriv,hCoeff oX,hu',hNativeNew,hNewClause,hCarry⟩

theorem actual_repaired_sphere_supplier_literal : repairedSphereSupplierLiteralTarget :=
  repairedSphereSupplier_exact.mp actual_repaired_sphere_supplier

end Poincare4D.ActualOriginalRepairedSphereLedger

#print axioms Poincare4D.ActualOriginalRepairedSphereLedger.actual_repaired_sphere_supplier
#print axioms Poincare4D.ActualOriginalRepairedSphereLedger.actual_repaired_sphere_supplier_literal
