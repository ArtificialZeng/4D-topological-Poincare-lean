import NativeChartGlobalSignBridgeAlgebra

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualNativeChartGlobalSignBridge
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Manifold
open ManifoldRelativeImmersion (JFour IPlane ICoord)
open ActualNativeChartMixedNonsingular ActualNativeOrientationNextSpec ActualIntersectionSign
open ActualOrientedPlumbingSigns ActualSphereCoorientationIndex TransverseSphereIntersections
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

def nativeToComplex : NativeFour ≃L[ℝ] (ℂ × ℂ) :=
  euclideanCoordinates4.trans complexPairContinuousEquiv.symm

def referenceComplexOrientation :
    Orientation ℝ (ℂ × ℂ) (Fin (Module.finrank ℝ (ℂ × ℂ))) :=
  tangentOrientationEquiv nativeToComplex.toLinearEquiv standardNativeOrientation

def referenceComplexSmoothOrientation : SmoothOrientation ICoord (ℂ × ℂ) :=
  euclideanSmoothOrientation (ℂ × ℂ) referenceComplexOrientation

def chartSourceOpen (c : PartialDiffeomorph JFour ICoord X (ℂ × ℂ) ∞) : Opens X :=
  ⟨c.source,c.open_source⟩

def restrictedChart (c : PartialDiffeomorph JFour ICoord X (ℂ × ℂ) ∞) :
    chartSourceOpen c → (ℂ × ℂ) := fun x=>c x.val

omit [T2Space X] [IsManifold JFour ∞ X] in
theorem restrictedChart_smooth
    (c : PartialDiffeomorph JFour ICoord X (ℂ × ℂ) ∞) :
    ContMDiff JFour ICoord ∞ (restrictedChart c) := by
  intro x
  exact (c.contMDiffOn.contMDiffAt (c.open_source.mem_nhds x.property)).comp x
    (contMDiff_subtype_val (I:=JFour) (U:=chartSourceOpen c)).contMDiffAt

omit [T2Space X] [IsManifold JFour ∞ X] in
theorem restrictedChart_bijective
    (c : PartialDiffeomorph JFour ICoord X (ℂ × ℂ) ∞) (x : chartSourceOpen c) :
    Bijective (mfderiv JFour ICoord (restrictedChart c) x) := by
  change Bijective (mfderiv JFour ICoord (fun p : chartSourceOpen c=>c p.val) x)
  rw [DifferentialGeometry.mfderiv_restrict_open]
  exact (DifferentialGeometry.VectorField.isInvertible_mfderiv_partialDiffeomorph
    c (by simp) x.property).bijective

def restrictedChartDerivative
    (c : PartialDiffeomorph JFour ICoord X (ℂ × ℂ) ∞) (x : chartSourceOpen c) :
    NativeFour ≃L[ℝ] (ℂ × ℂ) :=
  differentialEquivOfBijective JFour ICoord (restrictedChart c) (restrictedChart_bijective c) x

omit [T2Space X] [IsManifold JFour ∞ X] in
theorem restrictedChartDerivative_apply
    (c : PartialDiffeomorph JFour ICoord X (ℂ × ℂ) ∞)
    (x : chartSourceOpen c) (v : NativeFour) :
    restrictedChartDerivative c x v=mfderiv JFour ICoord c x.val v := by
  change mfderiv JFour ICoord (fun p : chartSourceOpen c=>c p.val) x v=_
  rw [DifferentialGeometry.mfderiv_restrict_open]
  rfl

def chartForwardFrame
    (c : PartialDiffeomorph JFour ICoord X (ℂ × ℂ) ∞) (x : chartSourceOpen c) :
    NativeFour ≃L[ℝ] NativeFour :=
  (restrictedChartDerivative c x).trans nativeToComplex.symm

/-- The genuine inverse differential, not a compatible-frame assumption. -/
def chartReferencePullback
    (c : PartialDiffeomorph JFour ICoord X (ℂ × ℂ) ∞) :
    SmoothOrientation JFour (chartSourceOpen c) :=
  pullbackSmoothOrientation JFour ICoord (restrictedChart c)
    (restrictedChart_smooth c) (restrictedChart_bijective c) referenceComplexSmoothOrientation

def ambientRestrictedOrientation
    (oX : DifferentialGeometry.ManifoldOrientation JFour X 4)
    (c : PartialDiffeomorph JFour ICoord X (ℂ × ℂ) ∞) :
    SmoothOrientation JFour (chartSourceOpen c) :=
  restrictSmoothOrientation JFour (chartSourceOpen c) (ambientSmoothOrientation oX)

omit [T2Space X] in
theorem chartReferencePullback_value
    (c : PartialDiffeomorph JFour ICoord X (ℂ × ℂ) ∞) (x : chartSourceOpen c) :
    (chartReferencePullback c).val x=
      Orientation.map _ (chartForwardFrame c x).symm.toLinearEquiv standardNativeOrientation := by
  change tangentOrientationEquiv (restrictedChartDerivative c x).symm.toLinearEquiv
    (tangentOrientationEquiv nativeToComplex.toLinearEquiv standardNativeOrientation)=_
  rw [←tangentOrientationEquiv_trans,tangentOrientationEquiv_self]
  rfl

omit [T2Space X] in
theorem actual_orientation_agreement_locallyConstant
    (oX : DifferentialGeometry.ManifoldOrientation JFour X 4)
    (c : PartialDiffeomorph JFour ICoord X (ℂ × ℂ) ∞) :
    IsLocallyConstant (fun x : chartSourceOpen c=>
      (ambientRestrictedOrientation oX c).val x=(chartReferencePullback c).val x) :=
  smoothOrientation_agreement_locallyConstant JFour
    (ambientRestrictedOrientation oX c) (chartReferencePullback c)

end Poincare4D.ActualNativeChartGlobalSignBridge
#print axioms Poincare4D.ActualNativeChartGlobalSignBridge.chartReferencePullback
#print axioms Poincare4D.ActualNativeChartGlobalSignBridge.actual_orientation_agreement_locallyConstant
