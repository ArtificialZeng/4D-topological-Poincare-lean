import LensCutBridge
noncomputable section
set_option autoImplicit false
open Set Function Metric Topology
open scoped Manifold ContDiff Classical unitInterval
namespace Poincare4D.ActualOriginalLensCutBridge
open ManifoldRelativeImmersion ActualImmersionSelfPairs
open OriginalRawGenericWhitneyFilling ActualGlobalPlumbingCompatibility
open ActualPlumbingCutPresentation ActualRealizedPlumbingCut
open ActualOriginalLensRoundRooms WholeWhitneyCollar ActualWhitneyCircle
open ActualCollarImmersionBridge ActualWholeWhitneyBoundarySection

theorem originalLensCutBridge_expanded :
  originalLensRoundRoomsTarget →
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ → X) (P : IsolatedDoublePointPacket d complexLens)
    (G : CompatiblePlumbingData d complexLens P)
    (n : ℕ) (κ : P.representatives ≃ Fin n) (rmax : ℝ), 0 < rmax →
    ∃ (a : ℝ) (ha : CutRadius G a) (r : ℝ),
      0 < r ∧ r < min rmax G.rho ∧ r / 2 < a ∧ a < GlobalSelfPlumbing.portRadius ∧
      ∃ h : complexLens ≃ₜ closedBall (0 : ℂ) (FiniteKinkPorts.outerRadius n),
        (∀ t : unitInterval, (h (sourceLensHomeo.symm (lensDiam t))).val =
          FiniteKinkPorts.outerRadius n • (semicirclePoint t true).val) ∧
        (∀ t : unitInterval, (h (sourceLensHomeo.symm (lensUpper t))).val =
          FiniteKinkPorts.outerRadius n • (semicirclePoint t false).val) ∧
        (∀ (i : P.representatives) (side : Bool) (u : ℂ) (hu : ‖u‖ ≤ a),
          (h ⟨center (i,side)+u, interior_subset (source_interior_radius G ha (i,side)
            (by simpa [Metric.mem_closedBall, dist_eq_norm] using hu))⟩).val =
            FiniteKinkPorts.center (κ i,side) + (GlobalSelfPlumbing.portRadius/a) • star u) ∧
        Nonempty (RealizedCut G a r ha) := by
  exact originalLensCutBridgeTarget_holds
end Poincare4D.ActualOriginalLensCutBridge
