import NativeCancelEndNeighborhood
import NativeOpenEndPair
import CancelOriginalMorseTarget
import NativeCancelInteriorBadSetConsumer
import NativeAvoidingTransitConsumers

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.NativeCancelEndNeighborhoodConsumers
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


variable [T2Space P]
open NativeCancelEndNeighborhoodTargets

/-- Unchanged original native raw inputs; genuine OPEN end equality output. -/
theorem exact_frozen_open_end_target :
    nativeCancelEndNeighborhoodTarget (P:=P) (U:=U) (g:=g) (a:=a) (b:=b) :=
  NativeCancelEndNeighborhood.nativeCancelEndNeighborhoodTarget_holds

/-- The full original binder is expanded, exposing every raw geometric input. -/
theorem expanded_original_open_end_target :
∀ {p q : CappedCylinder (U:Set P)}
    (D : GradientLikeStrip fiveModel g a b {p,q}) (F : RelativeGradientFlow D)
    (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
    (hp : p∈({p,q}:Finset (CappedCylinder (U:Set P))))
    (hq : q∈({p,q}:Finset (CappedCylinder (U:Set P)))) {ε : ℝ}
    (hε : 0<ε)
    (hchart : ∀ r hr, (D.chart r hr).r₀^2<2*ε ∧ 8*ε<D.rm r hr^2)
    (hlt : g p+2*ε<g q) (C : CanonicalBufferCone D F hp hq ε)
    (K : NativeFullCancelConsts C.data C.σ ε)
    (_G : NativeGood C K hg hε hchart hlt)
    (Φ : Flow ℝ (CappedCylinder (U:Set P))),
    let k := GoodCancelConsts.parameters C K hg hε hchart hlt
    (∀ z, IsMIntegralCurve (fun t=>Φ t z) k.field) →
    ∃ g' : CappedCylinder (U:Set P)→ℝ,
      ModifiedWithin g a b g' ∧ MorseStrip fiveModel g' a b ∧
      (∀ x, g' x∈Ioo a b → ¬ IsCriticalPointAt fiveModel g' x) ∧
      ∃ O : Set (CappedCylinder (U:Set P)), IsOpen O ∧
        range (bottom (U:Set P))∪range (top (U:Set P)) ⊆ O ∧ EqOn g' g O := by
  exact NativeCancelEndNeighborhood.nativeCancelEndNeighborhoodTarget_holds

/-- EXACT consumer already frozen by the real countable MorseData author;
there is no per-pair open-neighborhood hypothesis remaining for that node. -/
theorem exact_original_morse_single_pair_request :
    CancelOriginalMorse.singlePairOpenEndTarget (U:=U) (g:=g) :=
  NativeOpenEndPair.nativeOpenEndPairTarget_holds

#print axioms exact_frozen_open_end_target
#print axioms expanded_original_open_end_target
#print axioms exact_original_morse_single_pair_request
end Poincare4D.NativeRelativeCriticalSwap.NativeCancelEndNeighborhoodConsumers
