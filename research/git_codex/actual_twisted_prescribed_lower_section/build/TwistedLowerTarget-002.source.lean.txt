import NativeTwistRoomTarget
import PositiveFinal
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualTwistedPrescribedLowerSection
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open NormalTubeParallelTransversality ActualOpenEdgeWhitney
open ManifoldRelativeImmersion ActualCollarImmersionBridge
open SameRichCollarGenericDisk ActualLowerWhitneyRepresentative CanonicalSphereArcNormal
open ActualBoundaryTwistStrip EndpointFlatTwistStrip ClosedBoundaryTwistPatch ActualNativeTwistRoom
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
abbrev patchPlaneModel := 𝓘(ℝ,ActualBoundaryTwistStrip.Plane)
def affine (ε τ : ℝ) (x : ActualBoundaryTwistStrip.Four) : ActualBoundaryTwistStrip.Four :=
  ![1/2+ε*(x 0-τ),ε*x 1,ε*x 2,ε*x 3]
def modelPatch (σ : Bool) : ActualBoundaryTwistStrip.Plane→ActualBoundaryTwistStrip.Four :=
  if σ then ActualPositiveBoundaryTwist.Fplus else completePatch
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q}
  {a : NormalBall r} {b : NormalBall s}
variable {A : TubeArcData O T Q S a b} {γL γR : ℝ→CellBoundary 3}
  {E : OpenTwoMatchedEdges O T Q S a b A γL γR}
  {W : OpenWholeCollar O T Q S a b E} {F : C(Lens,X)} {N : Set (ℝ×ℝ)}
  {B : ProtectedGenericDisk W.collar F N}

def nativePatch (room : NativeRoom A E W F N B) (ε τ : ℝ) (σ : Bool) : ℝ×ℝ→X :=
  room.chart ∘ affine ε τ ∘ modelPatch σ
def patchSource (room : NativeRoom A E W F N B) (ε τ : ℝ) (σ : Bool) : Set (ℝ×ℝ) :=
  (affine ε τ ∘ modelPatch σ) ⁻¹' room.chart.source
abbrev NewPatchQuotient (room : NativeRoom A E W F N B) (ε τ : ℝ) (σ : Bool) (q : ℝ×ℝ) :=
  TangentSpace JFour (nativePatch room ε τ σ q) ⧸
    (mfderiv patchPlaneModel JFour (nativePatch room ε τ σ) q).range

def NativeDifferentialOutput (room : NativeRoom A E W F N B) (ε τ : ℝ) : Prop :=
  (∀ x∈room.chart.source, Injective (mfderiv sourceModel JFour room.chart x)) ∧
  (∀ σ : Bool, ContMDiffOn patchPlaneModel JFour ∞ (nativePatch room ε τ σ) (patchSource room ε τ σ) ∧
    ∀ q∈patchSource room ε τ σ,
      mfderiv patchPlaneModel JFour (nativePatch room ε τ σ) q=
        (mfderiv sourceModel JFour room.chart (affine ε τ (modelPatch σ q))).comp
          ((ε • ContinuousLinearMap.id ℝ ActualBoundaryTwistStrip.Four).comp (fderiv ℝ (modelPatch σ) q)) ∧
      Injective (mfderiv patchPlaneModel JFour (nativePatch room ε τ σ) q))

def BottomOutput (room : NativeRoom A E W F N B) (ε τ : ℝ) : Prop :=
  ∀ σ : Bool, ∀ u∈Icc (0:ℝ) 1, |(1/2+ε*(u-τ))-1/2|<room.delta →
    ∃ h : nativePatch room ε τ σ (u,0)=normalSlice O T a (γL (1/2+ε*(u-τ))),
      (h ▸ mfderiv sourceModel JFour room.chart (affine ε τ (modelPatch σ (u,0))) ClosedBoundaryTwistPatch.e1)=
        lowerNativeLift O T a γL room.sphere.normal (1/2+ε*(u-τ)) ∧
      (Submodule.Quotient.mk
        (h.symm ▸ lowerNativeLift O T a γL room.sphere.normal (1/2+ε*(u-τ))) :
          NewPatchQuotient room ε τ σ (u,0))≠0

def nativeDifferentialTarget : Prop := ∀ (room : NativeRoom A E W F N B) (ε τ : ℝ),
  0<ε → NativeDifferentialOutput room ε τ

def twistedPrescribedLowerTarget : Prop := ∀ (room : NativeRoom A E W F N B),
  ∃ τ : ℝ, 1/4<τ ∧ τ<3/4 ∧ flatTime τ=1/4 ∧ 0<deriv flatTime τ ∧
    ActualPositiveBoundaryTwist.positiveGeometryAt τ ∧
    ∀ ε : ℝ, 0<ε → NativeDifferentialOutput room ε τ ∧ BottomOutput room ε τ
end Poincare4D.ActualTwistedPrescribedLowerSection
