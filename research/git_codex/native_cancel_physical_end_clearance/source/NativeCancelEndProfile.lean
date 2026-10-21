import NativeCancelEndHeights
import NativeCancelTimeCalculus

/-! Frozen raw physical-end agreement for the SAME supplied cancellation flow
on the original capped W. Existing support clearance is not a new premise. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.NativeCancelPhysicalEnds
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open CanonicalCancelConsts CancelBufferCone GoodCancelConsts NativeFullCancelConstsTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

open Poincare4D.NativeCancelTimeCalculus Poincare4D.NativeCancelInterpolation

/-- The actual common scalar end profile of the existing cancellation
interpolation. It is the identity outside the original open strip. -/
def endHeightProfile (a b h r : ℝ) : ℝ :=
  if r∈Ioo a b then a+Interp.interpolation (b-a) h (b-r) (r-a) else r

/-- Actual existing Transit.g on physical ends equals the common scalar
profile of the ORIGINAL g. The only linking premise is literal equality of
the two already constructed vector fields, never the desired end equation.
The actual Transit supplied by NativeCancelModificationCore has hfield=rfl. -/
theorem transit_modified_height_on_physical_ends
    {p q : CappedCylinder (U:Set P)}
    {D : GradientLikeStrip fiveModel g a b {p,q}} {F : RelativeGradientFlow D}
    {hp : p∈({p,q}:Finset (CappedCylinder (U:Set P)))}
    {hq : q∈({p,q}:Finset (CappedCylinder (U:Set P)))}
    (k : NativeCancelFieldAssembly.Parameters D F hp hq)
    {c : SourceData fiveModel g a b} (T : Transit c)
    (hfield : T.cancellationField=k.field)
    {x : CappedCylinder (U:Set P)}
    (hx : x∈range (bottom (U:Set P))∪range (top (U:Set P))) :
    T.g x=endHeightProfile a b c.η₀ (g x) := by
  have hcurve : ∀ z,IsMIntegralCurve (fun t=>T.cancellationFlow t z) k.field := by
    rw [←hfield]
    exact T.isMIntegralCurve_cancellationFlow
  by_cases hmem : g x∈Ioo a b
  · have hxg := Ioo_subset_Icc_self hmem
    have h₀ := T.τ₀_spec hxg
    have h₁ := T.τ₁_spec hxg
    have hτ₀ := bottom_hit_time_on_physical_end k T.cancellationFlow hcurve
      hx hxg h₀.1 h₀.2.1
    have hτ₁ := top_hit_time_on_physical_end k T.cancellationFlow hcurve
      hx hxg h₁.1 h₁.2.1
    rw [T.g_of_mem hmem,endHeightProfile,ite_eq_left hmem,hτ₀,hτ₁]
  · rw [T.g_of_notMem hmem,endHeightProfile,ite_eq_right hmem]

#print axioms transit_modified_height_on_physical_ends
end Poincare4D.NativeRelativeCriticalSwap.NativeCancelPhysicalEnds
