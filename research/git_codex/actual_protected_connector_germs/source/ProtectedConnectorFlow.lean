import ProtectedConnectorField

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ProtectedConnectorFlow
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism NativeComparisonTransport CountableMorseSupplier ProperMorseHandleCharts
open NativeRelativeCriticalSwap NativeFlow NativeBoundaryFlow RegularLevelSmoothTransport
open ProtectedConnectorTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
  {O U0 U1 : Set (CappedCylinder (U:Set P))} {a b eta : ℝ}
  {gamma : ℝ→CappedCylinder (U:Set P)}
  {X0 X1 : (x : CappedCylinder (U:Set P))→TangentSpace nativeModel x}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

/-- The field vanishes on a true open whole-end neighbourhood. This implies
support separation and native tangency, so existing compact-field completeness
and smooth-dependence suppliers construct the actual complete flow. -/
theorem exists_complete_protected_flow (A : ProtectedField g O a b eta gamma X0 X1 U0 U1) : Nonempty (CompleteProtectedFlow A) := by
  have hsupE : tsupport A.V⊆A.endOpenᶜ :=
    closure_minimal (fun x hx he=>hx (A.zeroEnds x he)) A.openEnd.isClosed_compl
  have htan : TangentToEnds U A.V := by
    intro x hx
    change NormedSpace.fromTangentSpace (BoundaryCompatibleSeed.height U x)
      (mfderiv nativeModel 𝓘(ℝ,ℝ) (BoundaryCompatibleSeed.height U) x (A.V x))=0
    rw [A.zeroEnds x (A.containsEnds hx),map_zero]
    exact map_zero _
  have hc := exists_capped_complete_solution_family U A.V A.smooth htan A.compact
  obtain ⟨Φ,hzero,hcurve,hadd,hsm,hends,hstationary⟩ :=
    exists_smooth_native_complete_family U A.V A.compact hc
  have hround : toNativeField (toFiveField A.V)=A.V := funext (toNativeField_toFiveField A.V)
  refine ⟨{
    flow := fun t x=>Φ x t
    initial := hzero
    integral := hcurve
    integralFive := ?_
    add := fun x s t=>by simpa only [add_comm] using (hadd x s t).symm
    smooth := hsm
    smoothFive := jointFlow_smooth_five_of_native Φ hsm
    stationary := hstationary
    fixedEndOpen := ?_ }⟩
  · intro x
    apply integralCurve_five_of_native (toFiveField A.V) (Φ x)
    rw [hround]
    exact hcurve x
  · intro x hx t
    exact hstationary x (fun ht=>(hsupE ht) hx) t

#print axioms exists_complete_protected_flow
end Poincare4D.ProtectedConnectorFlow
