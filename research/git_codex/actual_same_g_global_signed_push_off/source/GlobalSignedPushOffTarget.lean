import SameGGlobalPushOffMain
import SameGPushNativeMain

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualSameGGlobalSignedPushOff
open Set Function Metric Topology
open scoped Manifold ContDiff BigOperators
open ManifoldRelativeImmersion ActualImmersionNormalFrame ActualImmersionSelfPairs
open ActualGlobalPlumbingCompatibility OriginalRawGenericWhitneyFilling
open ActualTriangularPlumbingIsotopy ActualSameGGlobalPushOff
open ActualSameGPushOffNativeSign

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {cap : ℂ → X} {P : IsolatedDoublePointPacket cap unitDisk}

/-- The sign read in the SAME actual free-normal quotient coordinates. It
is not an assertion of positive orientation of that free frame in X. -/
def originalNativeTag (G : CompatiblePlumbingData cap unitDisk P)
    (i : P.representatives) : ℤ :=
  if normalDet (G.jets.left i).change < 0 then -1 else 1

/-- An operator on an ACTUAL entire-source hit. The inverse of the actual
source-pair equivalence selects its unique sheet label; the value is the
shifted physical derivative, tangentTransport, quotient and actualNormalRead
of the previously frozen native operator, not the algebraic tag. -/
def hitNativeOperator (G : CompatiblePlumbingData cap unitDisk P) (δ : ℂ)
    (D : ∀ i, NativePushOperators G i δ)
    (e : (P.representatives × Bool) ≃ globalSourceHits G δ)
    (q : globalSourceHits G δ) : ℂ →ₗ[ℝ] ℂ :=
  let a := e.symm q
  if a.2 then rightNativeOperator G a.1 δ (D a.1).right_mem (D a.1).right_eq
  else leftNativeOperator G a.1 δ (D a.1).left_mem (D a.1).left_eq

/-- A finite integer sum on the literal global intersection set, with its
finiteness supplied by the actual global packet. -/
def globalHitNativeSum {G : CompatiblePlumbingData cap unitDisk P}
    (D : SameGGlobalPushOffData G) (δ : ℂ)
    (hd : δ ∈ ball (0 : ℂ) D.epsilon) (hn : δ ≠ 0)
    (N : ∀ i, NativePushOperators G i δ)
    (e : (P.representatives × Bool) ≃ globalSourceHits G δ) : ℤ :=
  letI : Fintype (globalSourceHits G δ) := (D.source_finite δ hd hn).fintype
  ∑ q : globalSourceHits G δ, nativeSign (hitNativeOperator G δ N e q)

/-- Genuine native signs on all global physical source hits, with the actual
label identification and both shifted operator identities for arbitrary
membership/equality proofs. No successful sign or sum is an input. -/
structure GlobalSignedHitData {G : CompatiblePlumbingData cap unitDisk P}
    (D : SameGGlobalPushOffData G) (δ : ℂ)
    (hd : δ ∈ ball (0 : ℂ) D.epsilon) (hn : δ ≠ 0) where
  operators : ∀ i, NativePushOperators G i δ
  left_det_nonzero : ∀ i,
    LinearMap.det (leftNativeOperator G i δ (operators i).left_mem (operators i).left_eq) ≠ 0
  right_det_nonzero : ∀ i,
    LinearMap.det (rightNativeOperator G i δ (operators i).right_mem (operators i).right_eq) ≠ 0
  left_sign : ∀ i,
    nativeSign (leftNativeOperator G i δ (operators i).left_mem (operators i).left_eq) =
      originalNativeTag G i
  right_sign : ∀ i,
    nativeSign (rightNativeOperator G i δ (operators i).right_mem (operators i).right_eq) =
      originalNativeTag G i
  hitEquiv : (P.representatives × Bool) ≃ globalSourceHits G δ
  hit_equiv_val : ∀ a, (hitEquiv a).val = indexedSourcePair G δ a
  inverse_hit_source : ∀ q : globalSourceHits G δ,
    q.val = indexedSourcePair G δ (hitEquiv.symm q)
  hit_left : ∀ i (hz : leftBase G i δ ∈ unitDisk)
    (he : leftPush G i δ (leftOffset G i δ) = cap (leftBase G i δ)),
    hitNativeOperator G δ operators hitEquiv (hitEquiv (i,false)) =
      leftNativeOperator G i δ hz he
  hit_right : ∀ i (hz : rightBase G i δ ∈ unitDisk)
    (he : rightPush G i δ (rightOffset G i δ) = cap (rightBase G i δ)),
    hitNativeOperator G δ operators hitEquiv (hitEquiv (i,true)) =
      rightNativeOperator G i δ hz he
  hit_det_nonzero : ∀ q, LinearMap.det (hitNativeOperator G δ operators hitEquiv q) ≠ 0
  hit_sign : ∀ q,
    nativeSign (hitNativeOperator G δ operators hitEquiv q) =
      originalNativeTag G (hitEquiv.symm q).1
  total : globalHitNativeSum D δ hd hn operators hitEquiv =
    (letI : Fintype P.representatives := P.representatives_finite.fintype
     2 * ∑ i : P.representatives, originalNativeTag G i)

/-- Upgrade the already actual global packet at every small nonzero normal
parameter. The numeric native bounds and signs must be proved internally. -/
def globalSignedPushOffFromDataTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap : ℂ → X) (_hd : ContMDiff IPlane JFour ∞ cap)
    (P : IsolatedDoublePointPacket cap unitDisk) (G : CompatiblePlumbingData cap unitDisk P)
    (_hfree : G.jets.free.H = G.H)
    (_oX : DifferentialGeometry.ManifoldOrientation JFour X 4)
    (D : SameGGlobalPushOffData G) (δ : ℂ)
    (hd : δ ∈ ball (0 : ℂ) D.epsilon) (hn : δ ≠ 0),
    Nonempty (GlobalSignedHitData D δ hd hn)

/-- Full actual generic producer: no successful global packet, signs, finite
sum, boundary framing or Euler identity is an input. Empty representatives
and the empty global intersection set are allowed. -/
def sameGGlobalSignedPushOffTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap : ℂ → X) (_hd : ContMDiff IPlane JFour ∞ cap)
    (P : IsolatedDoublePointPacket cap unitDisk) (G : CompatiblePlumbingData cap unitDisk P)
    (_hfree : G.jets.free.H = G.H)
    (_oX : DifferentialGeometry.ManifoldOrientation JFour X 4),
    ∃ D : SameGGlobalPushOffData G,
      ∀ (δ : ℂ) (hd : δ ∈ ball (0 : ℂ) D.epsilon) (hn : δ ≠ 0),
        Nonempty (GlobalSignedHitData D δ hd hn)

end Poincare4D.ActualSameGGlobalSignedPushOff
#print axioms Poincare4D.ActualSameGGlobalSignedPushOff.globalSignedPushOffFromDataTarget
#print axioms Poincare4D.ActualSameGGlobalSignedPushOff.sameGGlobalSignedPushOffTarget
