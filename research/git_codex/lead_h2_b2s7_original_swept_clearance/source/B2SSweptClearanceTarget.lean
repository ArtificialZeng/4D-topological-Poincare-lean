import B2SFixedCollar
import B2SCollarCrossingOrbit
import NativeCancelInteriorBadSet
import NativeAvoidingTransit

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.B2S
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open NativeRelativeCriticalSwap NativeCancelTimeCalculus
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private local instance fiveIsManifold : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D}

/-- The literal finite sweep by the complete original flow. -/
def originalSweep (C : NativePair S) (L : ℝ) (B : Set (W U)) : Set (W U) :=
  (fun z : ℝ × W U => C.flow.flow z.1 z.2) '' (Icc (-L) L ×ˢ B)

/-- The precise clearance required of the entire original orbit closure. -/
def originalCancellationRoom (D : BoundaryData Z) : Set (W U) :=
  interior Z.carrier \ closure D.N

/-- A neighborhood of the exact connecting orbit with its closed finite
sweep in the original safe room. -/
structure OriginalSweptRoom {C : NativePair S} (X : OneCrossing C) (L : ℝ) where
  L_nonneg : 0 ≤ L
  O : Set (W U)
  open_O : IsOpen O
  orbit_in : closure (range X.gamma) ⊆ O
  compact_closure : IsCompact (closure O)
  sweep_in : originalSweep C L (closure O) ⊆ originalCancellationRoom D
  sweep_interior : ∀ x ∈ originalSweep C L (closure O), nativeModel.IsInteriorPoint x

/-- The exact finite support for the supplied native transit and its field.
The comparison field is the literal original strip field. -/
def OriginalSweptCalibration {C : NativePair S} {X : OneCrossing C}
    (R : OriginalSweptRoom X (C.b - C.a))
    {hp : C.p ∈ ({C.p,C.q} : Finset (W U))} {hq : C.q ∈ ({C.p,C.q} : Finset (W U))}
    (k : NativeCancelFieldAssembly.Parameters C.strip C.flow hp hq)
    {c : SourceData fiveModel S.f C.a C.b} (tr : Transit c) : Prop :=
  ∃ K : Set (W U),
    K = originalSweep C (C.b - C.a) (NativeCancelInteriorBadSet.badSet k) ∧
    K ⊆ originalSweep C (C.b - C.a) (closure R.O) ∧
    InteriorSupport Z D K ∧ K ⊆ originalCancellationRoom D ∧
    (∀ x ∈ K, nativeModel.IsInteriorPoint x) ∧
    EqOn (NativeRelativeCancelTransit.calibrated tr) S.f Kᶜ ∧
    (∀ x ∉ K, k.field x = C.strip.V x) ∧
    ∃ O : Set (W U), IsOpen O ∧ closure D.N ⊆ O ∧
      ∀ x ∈ O, NativeRelativeCancelTransit.calibrated tr =ᶠ[𝓝 x] S.f

end Poincare4D.B2S
