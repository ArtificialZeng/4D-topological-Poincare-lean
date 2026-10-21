import NativeCancelEndNeighborhoodTarget
import NativeCancelChosenTransit
import NativeEndTubeNeighborhood
import NativeAvoidingTransit
import NativeCancelInteriorBadSet
import NativeCancelPhysicalEnds

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.NativeCancelEndNeighborhood
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open CanonicalCancelConsts CancelBufferCone GoodCancelConsts NativeFullCancelConstsTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance


open NativeCancelTimeCalculus NativeCancelEndNeighborhoodTargets

/-- The actual calibrated cancellation fixes a whole OPEN neighborhood of
both physical ends. Every compact bad-set, invariance and finite-time
avoidance obligation is supplied by the original canonical construction. -/
theorem nativeCancelEndNeighborhoodTarget_holds [T2Space P] :
    nativeCancelEndNeighborhoodTarget (P:=P) (U:=U) (g:=g) (a:=a) (b:=b) := by
  intro p q D F hg hp hq ε hε hchart hlt C K G Φ k hcurve
  obtain ⟨c,T,hfield,hflow⟩ := NativeCancelChosenTransit.nativeChosenTransitTarget_holds
    D F hg hp hq hε hchart hlt C K G Φ hcurve
  let A := NativeCancelInteriorBadSet.badSet k
  let S : Set (CappedCylinder (U:Set P)) :=
    range (bottom (U:Set P))∪range (top (U:Set P))
  have hA : IsClosed A := NativeCancelInteriorBadSet.isClosed_badSet k
  have hdisj : Disjoint S A := (NativeCancelInteriorBadSet.badSet_disjoint_ends k).symm
  have hinv : ∀ t : ℝ, MapsTo (Φ t) S S := by
    intro t x hx
    have H := NativeCancelPhysicalEnds.given_flow_physical_ends_iff k Φ hcurve x t
    rcases hx with hx|hx
    · exact Or.inl (H.1.mpr hx)
    · exact Or.inr (H.2.mpr hx)
  obtain ⟨O,hO,hSO,havoid⟩ := NativeCancelEndTubeNeighborhood.compact_time_orbit_avoidance
    (CappedCylinder (U:Set P)) Φ A S hA hdisj hinv (b-a) (sub_nonneg.mpr c.lt.le)
  have hunit : ∀ z, g z∈Icc a b → z∉A → dfV fiveModel g T.cancellationField z = -1 := by
    intro z hz hzA
    rw [hfield]
    exact NativeCancelInteriorBadSet.dfV_eq_neg_one_of_notMem_badSet k hz hzA
  refine ⟨NativeRelativeCancelTransit.calibrated T,
    NativeRelativeCancelTransit.calibrated_modifiedWithin T,
    NativeRelativeCancelTransit.calibrated_morseStrip T,
    fun _ hx=>NativeRelativeCancelTransit.calibrated_not_critical T hx,
    O,hO,hSO,?_⟩
  intro x hx
  apply NativeAvoidingTransit.calibrated_eq_of_finite_avoidance T A hunit
  intro t ht
  rw [hflow]
  exact havoid x hx t ht

#print axioms nativeCancelEndNeighborhoodTarget_holds
end Poincare4D.NativeRelativeCriticalSwap.NativeCancelEndNeighborhood
