import ZeroPrescribedTarget
import PrescribedNormalCompletion
import ActualImmersedNormalThickeningCore
import HomotopyZeroExtensionTarget

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric Bundle
open scoped Manifold ContDiff Classical unitInterval
namespace Poincare4D.ActualPrescribedThickeningNextSpec
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open NormalTubeParallelTransversality ActualOpenEdgeWhitney ActualCornerCollarGerms
open ActualLowerWhitneyRepresentative ActualZeroCornerLowerDeterminant
open ActualZeroCornerSignConstancy ActualOneCornerLowerCoefficient
open ActualImmersionSelfPairs ManifoldRelativeImmersion ActualImmersionNormalFrame ActualNormalQuotientBundle
open SameRichCollarGenericDisk ActualCollarImmersionBridge ActualTransverseSphereCornerChart
open PrescribedCornerNormalFrame PrescribedLocalCornerPatch
open ActualWholeWhitneyBoundarySection ActualIntegerFramingObstruction
open ActualWhitneyBoundaryFraming ActualWhitneyBoundaryExtension ActualWhitneyCircle
open ActualWholeBoundaryInteger ActualNativeTwistRoom ActualNativeTwistFitting
open ActualFramingCoordinateNaturality
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q}
  {a : NormalBall r} {b : NormalBall s}
variable {A : TubeArcData O T Q S a b} {γL γR : ℝ → CellBoundary 3}
  {E : OpenTwoMatchedEdges O T Q S a b A γL γR}


variable {W : OpenWholeCollar O T Q S a b E} {F : C(Lens,X)} {N : Set WholeWhitneyCollar.Plane}


open ActualPrescribedFramingConsumerSpec ActualIntegerGlobalInsertionSpec

open ActualIntegerPrescribedSection ActualGeneralRelativeMatching
open ActualIntegerUniformFitting ActualIntegerNativeRatioTraces
open ActualIntegerNativeQuotientTransition ActualIntegerCommonOrientation
open ActualOriginalDiskIsolation EndpointFlatTwistStrip


open ActualOriginalZeroPrescribedFraming ActualImmersedNormalThickening
open ActualSmoothPrescribedBoundaryGerm

/-- Same-map actual immersed normal tube retaining the supplied native vector as
its literal first normal derivative. This is not an embedding or an attaching pair. -/
structure PrescribedThickening (d : ℂ → X) (K O : Set ℂ)
    (u : ∀ z : ℂ, TangentSpace JFour (d z)) where
  omega : Set ℂ
  omega_open : IsOpen omega
  contains : K ⊆ omega
  subset : omega ⊆ O
  second : ∀ z : ℂ, TangentSpace JFour (d z)
  second_smooth : ContMDiffOn IPlane JFour.tangent ∞
    (fun z => (⟨d z, second z⟩ : TangentBundle JFour X)) omega
  normal_basis : ∀ z ∈ omega,
    ∃ b : Module.Basis (Fin 2) ℝ (DiskNormalQuotient d z),
      b 0 = Submodule.Quotient.mk (u z) ∧
      b 1 = Submodule.Quotient.mk (second z)
  radius : ℝ
  radius_pos : 0 < radius
  H : ℂ × ℂ → X
  smooth : ContMDiffOn (IPlane.prod IPlane) JFour ∞ H
    (omega ×ˢ Metric.ball (0 : ℂ) radius)
  zero : ∀ z ∈ omega, H (z, 0) = d z
  jet : ∀ z ∈ omega, ∀ a w : ℂ,
    mfderiv (IPlane.prod IPlane) JFour H (z, 0) (a, w) =
      mfderiv IPlane JFour d z a + w.re • u z + w.im • second z
  first : ∀ z ∈ omega,
    mfderiv (IPlane.prod IPlane) JFour H (z, 0) (0, 1) = u z
  rank : ∀ p ∈ omega ×ˢ Metric.ball (0 : ℂ) radius,
    Injective (mfderiv (IPlane.prod IPlane) JFour H p)

/-- New real producer: no thickening, normal frame or successful first jet is an
input. The existing completion and finite chart-motion producers supply them. -/
def prescribedNativeThickeningTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ → X) (_hd : ContMDiff IPlane JFour ∞ d)
    (K : Set ℂ) (_hK : IsCompact K) [ContractibleSpace K]
    (_hr : ∀ z ∈ K, Injective (mfderiv IPlane JFour d z))
    (_hi : ∀ z ∈ K, JFour.IsInteriorPoint (d z))
    (u : ∀ z : ℂ, TangentSpace JFour (d z))
    (O : Set ℂ) (_hO : IsOpen O) (_hKO : K ⊆ O)
    (_hu : ContMDiffOn IPlane JFour.tangent ∞
      (fun z => (⟨d z, u z⟩ : TangentBundle JFour X)) O)
    (_hn : ∀ z ∈ K, (Submodule.Quotient.mk (u z) : DiskNormalQuotient d z) ≠ 0),
    Nonempty (PrescribedThickening d K O u)

/-- Original consumer on the SAME correction already produced from the OLD disk.
No additional zero, frame, smooth germ, homotopy or tube is a success input.
The full boundary retains the OLD prescribed class by nonzero homotopy; the true
anchors retain its value. An actual open whole-frontier quotient germ is retained.
No claim of globally injective H, finite plumbing, or full attaching marks. -/
def originalSelectedPrescribedThickeningTarget : Prop :=
  ∀ (B : ProtectedGenericDisk W.collar F N)
    (theta : WholeBoundarySection B) (_hlit : LiteralTheta theta)
    (e : Lens ≃ₜ ClosedDisk) (he : BoundaryComparison e)
    (Dold : WholeBoundaryIntegerData B e he theta)
    (room : NativeRoom A E W F N B) (Ui : Set X) (τ ε : ℝ) (m : ℤ)
    (Z : ZeroPrescribedCorrection B theta e he Dold room Ui τ ε m),
    ∃ O : Set ℂ, IsOpen O ∧ ActualWholeWhitneyBoundarySection.complexLens ⊆ O ∧
      ∃ u : ∀ z : ℂ, TangentSpace JFour (Z.disk.beta z),
        ContMDiffOn IPlane JFour.tangent ∞
          (fun z => (⟨Z.disk.beta z, u z⟩ : TangentBundle JFour X)) O ∧
        (∀ z ∈ O, (Submodule.Quotient.mk (u z) : DiskNormalQuotient Z.disk.beta z) ≠ 0) ∧
        ∃ Tn : PrescribedThickening Z.disk.beta ActualWholeWhitneyBoundarySection.complexLens O u,
          ∃ U : Set ℂ, IsOpen U ∧ (∀ p : Frontier, (frontierBase p : ℂ) ∈ U) ∧
            ∃ g : ∀ z : ℂ, TangentSpace JFour (Z.disk.beta z),
              ContMDiffOn IPlane JFour.tangent ∞
                (fun z => (⟨Z.disk.beta z, g z⟩ : TangentBundle JFour X)) U ∧
              (∀ z ∈ U, (Submodule.Quotient.mk (g z) : DiskNormalQuotient Z.disk.beta z) ≠ 0) ∧
              ∃ V : Set ℂ, IsOpen V ∧ (∀ p : Frontier, (frontierBase p : ℂ) ∈ V) ∧
                V ⊆ U ∩ Tn.omega ∧
                (∀ z ∈ V, (Submodule.Quotient.mk (u z) : DiskNormalQuotient Z.disk.beta z) =
                  Submodule.Quotient.mk (g z)) ∧
                ∃ H : ∀ _t : unitInterval, ∀ p : Frontier,
                    DiskNormalQuotient Z.disk.beta (frontierBase p),
                  Continuous (fun q : unitInterval × Frontier =>
                    (⟨frontierBase q.2, H q.1 q.2⟩ : NormalTotal Z.disk.beta ActualWholeWhitneyBoundarySection.complexLens)) ∧
                  (∀ t p, H t p ≠ 0) ∧
                  (∀ p, H 0 p = Submodule.Quotient.mk
                    (transportedPrescribedLift B Z.disk theta p)) ∧
                  (∀ p, H 1 p = Submodule.Quotient.mk (u (frontierBase p))) ∧
                  (∀ p, ActualZeroFramingNextSpec.prescribedAnchor E p → ∀ t,
                    H t p = Submodule.Quotient.mk
                      (transportedPrescribedLift B Z.disk theta p))

#print axioms prescribedNativeThickeningTarget
#print axioms originalSelectedPrescribedThickeningTarget
end Poincare4D.ActualPrescribedThickeningNextSpec
