import SameGPushNativeMain

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualSameGVariablePushOffDiagonal
open Set Function Metric Topology
open scoped Manifold ContDiff
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualImmersionNormalFrame ActualImmersionSelfPairs ActualNormalTransition ActualDoublePointNormalForm
open ActualGlobalPlumbingCompatibility OriginalRawGenericWhitneyFilling
open ActualSameGPushOffNativeSign

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {cap : ℂ → X} {P : IsolatedDoublePointPacket cap unitDisk}

/-- The actual physical map, with a variable real-smooth normal field. -/
def variablePush (G : CompatiblePlumbingData cap unitDisk P) (h : ℂ → ℂ) (u : ℂ) : X :=
  G.H (u,h u)

/-- Actual native derivative of the physical variable push, transported to the
original cap tangent fiber, projected into its genuine quotient, read by SAME G. -/
def diagonalNativeOperator (G : CompatiblePlumbingData cap unitDisk P)
    (h : ℂ → ℂ) (z : ℂ) (hz : z∈unitDisk) (heq : variablePush G h z=cap z) : ℂ →ₗ[ℝ] ℂ :=
  (actualNormalRead G z hz).toLinearMap.comp
    ((Submodule.mkQ (show ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) from
        mfderiv IPlane JFour cap z).range).comp
      ((show EuclideanSpace ℝ (Fin 4) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) from
        tangentTransport heq).toLinearMap.comp
        (show ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) from
          mfderiv IPlane JFour (variablePush G h) z).toLinearMap))

/-- The literal native mixed-difference transversality at the actual common
point, not a determinant assigned by definition. -/
def actualDiagonalTransverse (G : CompatiblePlumbingData cap unitDisk P)
    (h : ℂ → ℂ) (z : ℂ) (heq : variablePush G h z=cap z) : Prop :=
  Surjective (nativeDifference cap (variablePush G h) z z (cap z) rfl heq)

structure VariableDiagonalOperator (G : CompatiblePlumbingData cap unitDisk P)
    (h : ℂ → ℂ) (z : ℂ) (hz : z∈unitDisk) where
  physical : variablePush G h z=cap z
  operator : diagonalNativeOperator G h z hz physical=(fderiv ℝ h z).toLinearMap

/-- No actual derivative, operator, zero-framing, Euler or room-success input.
The only field regularity is ordinary real differentiability at the true zero. -/
def sameGVariableDiagonalOperatorTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap : ℂ → X) (_hd : ContMDiff IPlane JFour ∞ cap)
    (P : IsolatedDoublePointPacket cap unitDisk) (G : CompatiblePlumbingData cap unitDisk P)
    (_hfree : G.jets.free.H=G.H) (h : ℂ → ℂ) (z : ℂ) (hz : z∈unitDisk),
    DifferentiableAt ℝ h z → h z=0 → Nonempty (VariableDiagonalOperator G h z hz)

/-- Actual determinant/sign and actual native transversality follow from the
same physical derivative. Native sign does not erase ambient orientation factor. -/
def sameGVariableDiagonalTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap : ℂ → X) (_hd : ContMDiff IPlane JFour ∞ cap)
    (P : IsolatedDoublePointPacket cap unitDisk) (G : CompatiblePlumbingData cap unitDisk P)
    (_hfree : G.jets.free.H=G.H) (h : ℂ → ℂ) (z : ℂ) (hz : z∈unitDisk),
    DifferentiableAt ℝ h z → h z=0 →
    ∃ D : VariableDiagonalOperator G h z hz,
      LinearMap.det (diagonalNativeOperator G h z hz D.physical)=
        LinearMap.det (fderiv ℝ h z).toLinearMap ∧
      nativeSign (diagonalNativeOperator G h z hz D.physical)=
        nativeSign (fderiv ℝ h z).toLinearMap ∧
      (actualDiagonalTransverse G h z D.physical ↔
        LinearMap.det (fderiv ℝ h z).toLinearMap≠0)

end Poincare4D.ActualSameGVariablePushOffDiagonal
#print axioms Poincare4D.ActualSameGVariablePushOffDiagonal.sameGVariableDiagonalOperatorTarget
#print axioms Poincare4D.ActualSameGVariablePushOffDiagonal.sameGVariableDiagonalTarget
