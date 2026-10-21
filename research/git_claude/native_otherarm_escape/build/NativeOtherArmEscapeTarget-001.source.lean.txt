import NativeCancelZetaLowerBound
import NativeBridgeClassBase
import NativeGoodPairScale

/-! Open native proof targets. This module specifies propositions only;
no theorem asserting any target is declared here. -/
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.NativeOtherArmEscapeTargets
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts CancelBufferCone
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P) → ℝ} {a b : ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance
variable {p q : CappedCylinder (U:Set P)}

/-- The opposite arm at the ORIGINAL epsilon, with exactly C's selected index. -/
def otherArmPoint
    (D : GradientLikeStrip fiveModel g a b {p,q}) (F : RelativeGradientFlow D)
    (hp : p ∈ ({p,q} : Finset (CappedCylinder (U:Set P))))
    (hq : q ∈ ({p,q} : Finset (CappedCylinder (U:Set P))))
    {ε : ℝ} (C : CanonicalBufferCone D F hp hq ε) : CappedCylinder (U:Set P) :=
  (D.chart q hq).χ
    (NativeBridgeArmGeometry.armPt (D.chart q hq) C.data.hkq ε (C.arm_index+1))

/-- The closed original p-model ball; this is not a perturbation support. -/
def closedPModelBall
    (D : GradientLikeStrip fiveModel g a b {p,q})
    (hp : p ∈ ({p,q} : Finset (CappedCylinder (U:Set P)))) : Set (CappedCylinder (U:Set P)) :=
  (D.chart p hp).χ '' {y | morseNorm 5 y ≤ D.rm p hp}

/-- CP0: identify the original good-pair arm with the one genuinely stored in C. -/
def nativeOtherArmIndexAlignmentTarget : Prop :=
  ∀ (D : GradientLikeStrip fiveModel g a b {p,q}) (F : RelativeGradientFlow D)
    (hp : p ∈ ({p,q} : Finset (CappedCylinder (U:Set P))))
    (hq : q ∈ ({p,q} : Finset (CappedCylinder (U:Set P))))
    (_hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g) {ε : ℝ}
    (_hε : 0 < ε) (_hgood : F.nativeGoodPairAt ε p q hp hq)
    (_hchart : ∀ r hr, (D.chart r hr).r₀^2 < 2*ε ∧ 8*ε < D.rm r hr^2)
    (_hlt : g p+2*ε < g q) (C : CanonicalBufferCone D F hp hq ε),
  ∀ i : Fin 2,
    (D.chart q hq).χ (NativeBridgeArmGeometry.armPt (D.chart q hq) C.data.hkq ε i)
      ∈ F.indexZeroBasin p hp ↔ i = C.arm_index

/-- CP1: finite actual old-flow escape and avoidance on the SAME opposite arm.
The strict exit is to be obtained from existing leftSphere_terminal/bottom. -/
def nativeOtherArmFiniteEscapeTarget : Prop :=
  ∀ (D : GradientLikeStrip fiveModel g a b {p,q}) (F : RelativeGradientFlow D)
    (hp : p ∈ ({p,q} : Finset (CappedCylinder (U:Set P))))
    (hq : q ∈ ({p,q} : Finset (CappedCylinder (U:Set P))))
    (_hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g) {ε : ℝ}
    (_hε : 0 < ε) (_hgood : F.nativeGoodPairAt ε p q hp hq)
    (_hchart : ∀ r hr, (D.chart r hr).r₀^2 < 2*ε ∧ 8*ε < D.rm r hr^2)
    (_hlt : g p+2*ε < g q) (C : CanonicalBufferCone D F hp hq ε),
  let z := otherArmPoint D F hp hq C
  z ∉ F.indexZeroBasin p hp ∧
    Antitone (fun t : ℝ => g (F.flow t z)) ∧
    (∀ s : ℝ, 0 ≤ s → F.flow s z ∉ closedPModelBall D hp) ∧
    ∃ T₂ : ℝ, 0 ≤ T₂ ∧ g (F.flow T₂ z) < a

/-- CP2: the uniform robust negative-sheet neighborhood needed by the
other-arm component of Good.harm. No exit, nonbasin or uniformity certificate
is an input. Avoidance of the entire perturbation support is a later consumer. -/
def nativeOtherArmRobustEscapeTarget : Prop :=
  ∀ (D : GradientLikeStrip fiveModel g a b {p,q}) (F : RelativeGradientFlow D)
    (hp : p ∈ ({p,q} : Finset (CappedCylinder (U:Set P))))
    (hq : q ∈ ({p,q} : Finset (CappedCylinder (U:Set P))))
    (_hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g) {ε : ℝ}
    (_hε : 0 < ε) (_hgood : F.nativeGoodPairAt ε p q hp hq)
    (_hchart : ∀ r hr, (D.chart r hr).r₀^2 < 2*ε ∧ 8*ε < D.rm r hr^2)
    (_hlt : g p+2*ε < g q) (C : CanonicalBufferCone D F hp hq ε),
  ∃ ρ₁ T₂ : ℝ, 0 < ρ₁ ∧ 0 ≤ T₂ ∧ ρ₁^2 ≤ ε ∧
    g (F.flow T₂ (otherArmPoint D F hp hq C)) < a ∧
    ∀ y : Fin 5 → ℝ,
      morseNormalForm (D.chart q hq).hk (g q) y = g q-ε →
      C.σ * CancelModel.uq (D.chart q hq).hk C.data.hkq y < 0 →
      4 * (‖negPart (D.chart q hq).hk y‖^2 * ‖posPart (D.chart q hq).hk y‖^2) ≤ ρ₁^4 →
      (∀ s ∈ Icc 0 T₂, F.flow s ((D.chart q hq).χ y) ∉ closedPModelBall D hp) ∧
      g (F.flow T₂ ((D.chart q hq).χ y)) < a

end Poincare4D.NativeRelativeCriticalSwap.NativeOtherArmEscapeTargets
