import VariablePushOffMain
import GlobalSignedPushOffMain
import VariableDiagonalTarget
import BoundaryIntegerDegreeTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualSameGVariableFieldEuler
open Set Function Metric Topology
open scoped Manifold ContDiff BigOperators
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualImmersionNormalFrame ActualImmersionSelfPairs
open ActualGlobalPlumbingCompatibility OriginalRawGenericWhitneyFilling
open ActualSameGGlobalPushOff ActualSameGGlobalSignedPushOff ActualSameGPushOffNativeSign
open ActualSameGVariablePushOffCollisions ActualSameGVariablePushOffDiagonal
open ActualBoundaryIntegerDegreeBridge ActualIntegerFramingObstruction

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {cap : ℂ → X} {P : IsolatedDoublePointPacket cap unitDisk}

/-- The TRUE physical derivative at EACH literal variable hit. No label,
algebraic sign, old fixed operator or Euler index occurs in this definition. -/
def actualVariableHitOperator (G : CompatiblePlumbingData cap unitDisk P)
    (h : ℂ → ℂ) (q : variableSourceHits G h) : ℂ →ₗ[ℝ] ℂ :=
  (actualNormalRead G q.val.1 q.property.1).toLinearMap.comp
    ((Submodule.mkQ (show ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) from
        mfderiv IPlane JFour cap q.val.1).range).comp
      ((show EuclideanSpace ℝ (Fin 4) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) from
        tangentTransport q.property.2.2.symm).toLinearMap.comp
        (show ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) from
          mfderiv IPlane JFour (fieldPush G h) q.val.2).toLinearMap))

/-- Integer sum on the literal actual hit subtype, from its TRUE derivative.
The producer separately proves actual finiteness and nonzero determinants. -/
def actualVariableHitTotal (G : CompatiblePlumbingData cap unitDisk P) (h : ℂ → ℂ) : ℤ :=
  ∑ᶠ q : variableSourceHits G h, nativeSign (actualVariableHitOperator G h q)

/-- Native-coordinate Euler/index computation. It retains the ambient free
frame factor and does not assert absolute ambient signs or an obstruction zero. -/
structure ActualVariableFieldEulerData {G : CompatiblePlumbingData cap unitDisk P}
    (D : SameGGlobalPushOffData G) (h : ℂ → ℂ) (δ : ℂ)
    (hh : ContDiff ℝ ∞ h) (hb : ∀ z ∈ sphere (0 : ℂ) 1, h z ≠ 0) where
  collisions : VariablePushOffCollisionData D h δ
  hit_finite : (variableSourceHits G h).Finite
  diagonal_operator : ∀ (z : ℂ) (_hz : z ∈ zeroSource unitDisk h)
    (hq : (z,z) ∈ variableSourceHits G h),
      actualVariableHitOperator G h ⟨(z,z),hq⟩ = (fderiv ℝ h z).toLinearMap
  left_operator : ∀ (i : P.representatives) (hz : leftBase G i δ ∈ unitDisk)
    (he : leftPush G i δ (leftOffset G i δ) = cap (leftBase G i δ))
    (hq : indexedSourcePair G δ (i,false) ∈ variableSourceHits G h),
      actualVariableHitOperator G h ⟨indexedSourcePair G δ (i,false),hq⟩ =
        leftNativeOperator G i δ hz he
  right_operator : ∀ (i : P.representatives) (hz : rightBase G i δ ∈ unitDisk)
    (he : rightPush G i δ (rightOffset G i δ) = cap (rightBase G i δ))
    (hq : indexedSourcePair G δ (i,true) ∈ variableSourceHits G h),
      actualVariableHitOperator G h ⟨indexedSourcePair G δ (i,true),hq⟩ =
        rightNativeOperator G i δ hz he
  hit_det_nonzero : ∀ q, LinearMap.det (actualVariableHitOperator G h q) ≠ 0
  native_total : actualVariableHitTotal G h = ComplexNormalIndex.normalIndex 1 h +
    (letI : Fintype P.representatives := P.representatives_finite.fintype
     2 * ∑ i : P.representatives, originalNativeTag G i)
  boundary_total : actualVariableHitTotal G h =
    integerWinding (boundaryLoop (r := 1) zero_lt_one hh.continuous.continuousOn hb) +
    (letI : Fintype P.representatives := P.representatives_finite.fintype
     2 * ∑ i : P.representatives, originalNativeTag G i)

/-- Given the SAME actual D, retain only real cap/free/orientation data,
primitive whole-foot constraints and explicit smooth finite regular field
inputs. A successful derivative, sign, sum or Euler identity is not an input. -/
def actualVariableFieldEulerFromDataTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap : ℂ → X) (_hc : ContMDiff IPlane JFour ∞ cap)
    (P : IsolatedDoublePointPacket cap unitDisk) (G : CompatiblePlumbingData cap unitDisk P)
    (_hfree : G.jets.free.H = G.H) (_oX : DifferentialGeometry.ManifoldOrientation JFour X 4)
    (D : SameGGlobalPushOffData G) (h : ℂ → ℂ) (δ : ℂ),
    VariableFieldConstraints D h δ → ∀ (hh : ContDiff ℝ ∞ h)
      (_hZ : (zeroSource unitDisk h).Finite) (hb : ∀ z ∈ sphere (0 : ℂ) 1, h z ≠ 0)
      (_hdet : ∀ z ∈ zeroSource unitDisk h, LinearMap.det (fderiv ℝ h z).toLinearMap ≠ 0),
      Nonempty (ActualVariableFieldEulerData D h δ hh hb)

/-- Internally supply the actual compact unit-disk global D, but do NOT
claim existence of a protected original h, prescribed Gamma graph, zero
boundary linking or positive absolute ambient free framing. -/
def actualVariableFieldEulerTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap : ℂ → X) (_hc : ContMDiff IPlane JFour ∞ cap)
    (P : IsolatedDoublePointPacket cap unitDisk) (G : CompatiblePlumbingData cap unitDisk P)
    (_hfree : G.jets.free.H = G.H) (_oX : DifferentialGeometry.ManifoldOrientation JFour X 4),
    ∃ D : SameGGlobalPushOffData G, ∀ (h : ℂ → ℂ) (δ : ℂ),
      VariableFieldConstraints D h δ → ∀ (hh : ContDiff ℝ ∞ h)
        (_hZ : (zeroSource unitDisk h).Finite) (hb : ∀ z ∈ sphere (0 : ℂ) 1, h z ≠ 0)
        (_hdet : ∀ z ∈ zeroSource unitDisk h, LinearMap.det (fderiv ℝ h z).toLinearMap ≠ 0),
        Nonempty (ActualVariableFieldEulerData D h δ hh hb)

end Poincare4D.ActualSameGVariableFieldEuler
#print axioms Poincare4D.ActualSameGVariableFieldEuler.actualVariableFieldEulerFromDataTarget
#print axioms Poincare4D.ActualSameGVariableFieldEuler.actualVariableFieldEulerTarget
