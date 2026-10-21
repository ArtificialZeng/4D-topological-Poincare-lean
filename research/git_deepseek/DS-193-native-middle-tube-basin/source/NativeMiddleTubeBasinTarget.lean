import NativeSheetNeighborhood
import NativeCancelMiddleTube

/-! Literal raw canonical closed-middle-tube consumer. Target definitions only;
no desired inverse/basin/Good assertion is an input or proved by this file. -/
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.NativeMiddleTubeBasinTargets
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open CancelBufferCone NativeLevelTransitionTargets NativeTransverseFieldTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
variable {U : Opens P} {g : CappedCylinder (U:Set P) → ℝ} {a b : ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

/-- The literal original closed middle tube, including BOTH height faces,
the transverse width boundary and the initially weak orientation boundary. -/
def canonicalClosedMiddleTube [_instT2 : T2Space P]
    {p q : CappedCylinder (U:Set P)}
    (D : GradientLikeStrip fiveModel g a b {p,q}) (F : RelativeGradientFlow D)
    (hp : p ∈ ({p,q} : Finset (CappedCylinder (U:Set P))))
    (hq : q ∈ ({p,q} : Finset (CappedCylinder (U:Set P))))
    {ε : ℝ} (C : CanonicalBufferCone D F hp hq ε) (δPrime : ℝ) :
    Set (CappedCylinder (U:Set P)) :=
  CancelMiddleTube.closedFlowTube F hq C.data.hkq
    (g p+C.data.γ-bufferEta D hp hq ε/2)
    (g q-C.data.ν+bufferEta D hp hq ε/2)
    (g q-C.data.ν) δPrime C.data.ν C.σ

/-- CP1: every point of the ACTUAL closed tube has the selected sheet's
coordinates, and its actual orbit reaches that very flowed sheet at c1.
Only the honest scalar width bound is an additional CP1 input. -/
def nativeMiddleTubeSheetInverseTarget [_instT2 : T2Space P] : Prop :=
  ∀ {p q : CappedCylinder (U:Set P)}
    (D : GradientLikeStrip fiveModel g a b {p,q}) (F : RelativeGradientFlow D)
    (_hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
    (hp : p ∈ ({p,q} : Finset (CappedCylinder (U:Set P))))
    (hq : q ∈ ({p,q} : Finset (CappedCylinder (U:Set P))))
    {ε : ℝ} (_hε : 0 < ε)
    (_hchart : ∀ r hr, (D.chart r hr).r₀^2 < 2*ε ∧ 8*ε < D.rm r hr^2)
    (_hlt : g p+2*ε < g q) (C : CanonicalBufferCone D F hp hq ε),
  ∀ δPrime : ℝ, 0 < δPrime → 2*δPrime^2+2*C.data.ν < D.rm q hq^2 →
    ∀ x ∈ canonicalClosedMiddleTube D F hp hq C δPrime,
      let v := nativeTransverseZeta F hq (g q-C.data.ν) x
      nativeTransverseCoordinates F hq (g q-C.data.ν) x =
        transitionSheet hq C.data.ν C.data.u₀ v ∧
      ‖v‖ ≤ δPrime ∧
      F.flow (g x-(g p+C.data.γ)) x =
        flowedTransitionSheet F hq (g p+C.data.γ) (g q-C.data.ν)
          C.data.ν C.data.u₀ v

/-- Principal new producer: construct a positive closed-width ceiling
BEFORE choosing FullCancelConsts, and prove the ENTIRE original closed
middle tube belongs to the actual p-basin for every smaller positive width.
No desired sheet inverse, basin inclusion or successful constants are inputs. -/
def nativeMiddleTubeBasinTarget [_instT2 : T2Space P] : Prop :=
  ∀ {p q : CappedCylinder (U:Set P)}
    (D : GradientLikeStrip fiveModel g a b {p,q}) (F : RelativeGradientFlow D)
    (_hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
    (hp : p ∈ ({p,q} : Finset (CappedCylinder (U:Set P))))
    (hq : q ∈ ({p,q} : Finset (CappedCylinder (U:Set P))))
    {ε : ℝ} (_hε : 0 < ε)
    (_hchart : ∀ r hr, (D.chart r hr).r₀^2 < 2*ε ∧ 8*ε < D.rm r hr^2)
    (_hlt : g p+2*ε < g q) (C : CanonicalBufferCone D F hp hq ε),
  ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀^2 < ε ∧ 2*δ₀^2+2*C.data.ν < D.rm q hq^2 ∧
    ∀ δPrime : ℝ, 0 < δPrime → δPrime ≤ δ₀ →
      canonicalClosedMiddleTube D F hp hq C δPrime ⊆ F.indexZeroBasin p hp

#check @nativeMiddleTubeSheetInverseTarget
#print nativeMiddleTubeSheetInverseTarget
#check @nativeMiddleTubeBasinTarget
#print nativeMiddleTubeBasinTarget
end Poincare4D.NativeRelativeCriticalSwap.NativeMiddleTubeBasinTargets
