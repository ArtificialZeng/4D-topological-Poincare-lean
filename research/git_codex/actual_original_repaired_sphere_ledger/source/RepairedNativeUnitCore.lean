import RepairedNativeUnitLiteral

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology
open scoped Manifold

namespace Poincare4D.ActualOriginalRepairedSphereLedger
open DifferentialGeometry.Topology (CellBoundary)
open ManifoldRelativeImmersion (JFour)
open ActualFixedSheetTransverseStep (MixedSpace MixedModel MixedVector)

theorem actual_repaired_native_unit : repairedNativeUnitTarget := by
  intro X _ _ S S' g p y hGerm hOld q hq hHit
  have hqPair : q = (y,p) := mem_singleton_iff.mp hq
  subst q
  have hProductGerm :
      S' ∘ (Prod.snd : MixedSpace → CellBoundary 3) =ᶠ[𝓝 (y,p)]
        S ∘ (Prod.snd : MixedSpace → CellBoundary 3) :=
    hGerm.comp_tendsto
      (continuousAt_snd : ContinuousAt (Prod.snd : MixedSpace → CellBoundary 3) (y,p))
  have hDerivative :
      (show MixedVector →L[ℝ] EuclideanSpace ℝ (Fin 4) from
        mfderiv MixedModel JFour (S' ∘ Prod.snd) (y,p)) =
      (show MixedVector →L[ℝ] EuclideanSpace ℝ (Fin 4) from
        mfderiv MixedModel JFour (S ∘ Prod.snd) (y,p)) := by
    rw [hProductGerm.mfderiv_eq (I := MixedModel) (I' := JFour)]
    rfl
  have hOldHit : g y = S p := hHit.trans hGerm.eq_of_nhds
  rw [hDerivative]
  exact hOld (y,p) (mem_singleton _) hOldHit

theorem actual_repaired_native_unit_literal : repairedNativeUnitLiteralTarget :=
  repairedNativeUnit_exact.mp actual_repaired_native_unit

end Poincare4D.ActualOriginalRepairedSphereLedger

#print axioms Poincare4D.ActualOriginalRepairedSphereLedger.actual_repaired_native_unit
#print axioms Poincare4D.ActualOriginalRepairedSphereLedger.actual_repaired_native_unit_literal
