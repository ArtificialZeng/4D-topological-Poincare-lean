import InteriorCorridorField

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.InteriorCorridorFlow
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism NativeComparisonTransport CountableMorseSupplier ProperMorseHandleCharts
open NativeRelativeCriticalSwap NativeFlow NativeBoundaryFlow RegularLevelSmoothTransport
open InteriorCorridorTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
  {K O : Set (CappedCylinder (U:Set P))}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

/-- The field vanishes on a true open whole-end neighbourhood. This implies
support separation and native tangency, so existing compact-field completeness
and smooth-dependence suppliers construct the actual complete flow. -/
theorem exists_complete_corridor_flow (A : InteriorField g K O) : Nonempty (CompleteCorridorFlow A) := by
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
    fixedEnds := ?_ }⟩
  · intro x
    apply integralCurve_five_of_native (toFiveField A.V) (Φ x)
    rw [hround]
    exact hcurve x
  · intro x hx t
    exact hstationary x (fun ht=>(hsupE ht) (A.containsEnds hx)) t

/-- The actual uniqueness-derived stationary law fixes the WHOLE open
zero-field end room, not just the end set. -/
theorem fixed_on_endOpen (A : InteriorField g K O) (F : CompleteCorridorFlow A)
    (x : CappedCylinder (U:Set P)) (hx : x∈A.endOpen) (t : ℝ) : F.flow t x=x := by
  have hsupE : tsupport A.V⊆A.endOpenᶜ :=
    closure_minimal (fun x hx he=>hx (A.zeroEnds x he)) A.openEnd.isClosed_compl
  exact F.stationary x (fun ht=>(hsupE ht) hx) t

#print axioms exists_complete_corridor_flow
end Poincare4D.InteriorCorridorFlow
