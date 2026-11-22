import B2CProductZeroOneCheckR3b
import B2CZeroOneProductWindowData
import B2CZeroOneProductGoodPairR3b
import Lean

noncomputable section
set_option autoImplicit false
open Set TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.B2S.StandaloneR3b
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse NativeRelativeCriticalSwap
open ZeroOne

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private local instance : IsManifold fiveModel ∞ ProductNativeR3b := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ ProductNativeR3b
  infer_instance

theorem productBorn_isolated_windowR3b (B : ProductBorn) :
    Nonempty (B2CIsolatedZeroOneWindowR3b (A := compactProductInputR3b) B.T) := by
  obtain ⟨K,G,F,ε,hp,hq,hCrit,hε,hR,hGood⟩ := B.native_good_pair_window
  exact B.fromNativeStrip G F ε hε hp hq hR hGood hCrit

/-- The 0/1 model has the literal pi1 input, a positive minimum count,
an actual one-crossing, and a cancellation that removes exactly its pair. -/
theorem exists_product_exercised_zero_oneR3b :
    ∃ (S : AdmissibleState compactProductInputR3b) (C : NativePair S.val)
      (_ : OneCrossing C) (T : AdmissibleState compactProductInputR3b),
      Pi1Data productTriadR2 ∧ Ordered S.val ∧ 0 < countIndex S.val 0 ∧
      Index S.val C.p = 0 ∧ Index S.val C.q = 1 ∧
      Crit S.val = {C.p,C.q} ∧ B2CActiveStripBand compactProductInputR3b S.val C.strip ∧
      Changes S.val T.val ∧ Crit T.val = Crit S.val \ {C.p,C.q} ∧
      Crit T.val = ∅ ∧ Allowed T.val {k | 1 ≤ k} ∧
      (∀ k, 2 ≤ k → countIndex T.val k = countIndex S.val k) :=
  exists_product_exercised_zero_one_of_windowR3b productBorn_isolated_windowR3b

end Poincare4D.B2S.StandaloneR3b

open Lean Elab Command in
run_cmd do
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let result ← collectAxioms `Poincare4D.B2S.StandaloneR3b.exists_product_exercised_zero_oneR3b
  unless result.all allowed.contains do throwError "Unexpected 0/1 exercise axioms {result}"
  logInfo m!"Checked the actual 0/1 exercise. Axioms {result}"
