import SameGGlobalPushOffMain

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualSameGVariablePushOffCollisions
open Set Function Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionSelfPairs
open ActualGlobalPlumbingCompatibility OriginalRawGenericWhitneyFilling
open ActualSameGGlobalPushOff ActualSameGPushOffCells

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {cap : ℂ → X} {S : Set ℂ} {P : IsolatedDoublePointPacket cap S}

def fieldPush (G : CompatiblePlumbingData cap S P) (h : ℂ → ℂ) (u : ℂ) : X :=
  G.H (u,h u)

def variableSourceHits (G : CompatiblePlumbingData cap S P) (h : ℂ → ℂ) : Set (ℂ × ℂ) :=
  {p | p.1 ∈ S ∧ p.2 ∈ S ∧ cap p.1 = fieldPush G h p.2}

def variablePhysicalHits (G : CompatiblePlumbingData cap S P) (h : ℂ → ℂ) : Set X :=
  cap '' (Prod.fst '' variableSourceHits G h)

def zeroSource (S : Set ℂ) (h : ℂ → ℂ) : Set ℂ := {u | u ∈ S ∧ h u = 0}

def diagonalZeros (S : Set ℂ) (h : ℂ → ℂ) : Set (ℂ × ℂ) :=
  (fun u : ℂ => (u,u)) '' zeroSource S h

/-- Primitive field/collar constraints only. BOTH closed source feet use
G.delta, not the smaller cells.s: opposite B-delta sources must also be
covered. Existence of such an original field is not asserted here. -/
structure VariableFieldConstraints {G : CompatiblePlumbingData cap S P}
    (D : SameGGlobalPushOffData G) (h : ℂ → ℂ) (δ : ℂ) : Prop where
  field_small : ∀ u ∈ S, h u ∈ ball (0 : ℂ) D.epsilon
  delta_small : δ ∈ ball (0 : ℂ) D.epsilon
  delta_nonzero : δ ≠ 0
  left_constant : ∀ i : P.representatives, ∀ v ∈ closedBall (0 : ℂ) G.delta,
    h (i.val.val.1+v) = δ
  right_constant : ∀ i : P.representatives, ∀ v ∈ closedBall (0 : ℂ) G.delta,
    h (i.val.val.2+v) = δ

/-- Complete ACTUAL variable-field hits, zero-set clean images and true
physical counts. Finite zero set is an explicit conditional input only for
finiteness/counting, not a claimed original field construction. -/
structure VariablePushOffCollisionData {G : CompatiblePlumbingData cap S P}
    (D : SameGGlobalPushOffData G) (h : ℂ → ℂ) (δ : ℂ) where
  collision_iff : ∀ z ∈ S, ∀ u ∈ S,
    cap z = fieldPush G h u ↔
      (z = u ∧ h u = 0) ∨ (z,u) ∈ range (indexedSourcePair G δ)
  source_exact : variableSourceHits G h = diagonalZeros S h ∪ range (indexedSourcePair G δ)
  source_disjoint : Disjoint (diagonalZeros S h) (range (indexedSourcePair G δ))
  zero_cap_injective : InjOn cap (zeroSource S h)
  physical_exact : variablePhysicalHits G h = cap '' zeroSource S h ∪ globalPhysicalHits G δ
  physical_disjoint : Disjoint (cap '' zeroSource S h) (globalPhysicalHits G δ)
  source_finite : (zeroSource S h).Finite → (variableSourceHits G h).Finite
  physical_finite : (zeroSource S h).Finite → (variablePhysicalHits G h).Finite
  source_count : ∀ _hZero : (zeroSource S h).Finite,
    (variableSourceHits G h).ncard = (zeroSource S h).ncard + 2 * Nat.card P.representatives
  physical_count : ∀ _hZero : (zeroSource S h).Finite,
    (variablePhysicalHits G h).ncard = (zeroSource S h).ncard + 2 * Nat.card P.representatives

/-- No successful collision/injection/count input. No smoothness is needed
for this exact set-theoretic classification of the real physical maps. -/
def variablePushOffCollisionsFromDataTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap : ℂ → X) (S : Set ℂ) (P : IsolatedDoublePointPacket cap S)
    (G : CompatiblePlumbingData cap S P) (D : SameGGlobalPushOffData G)
    (h : ℂ → ℂ) (δ : ℂ), VariableFieldConstraints D h δ →
      Nonempty (VariablePushOffCollisionData D h δ)

/-- Actual compact-source factory supplies the global packet internally.
The subsequent field collar conditions remain primitive requirements, not
an assertion that the original whole-disk field has been constructed. -/
def sameGVariablePushOffCollisionsTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap : ℂ → X) (S : Set ℂ), IsCompact S →
    ∀ (P : IsolatedDoublePointPacket cap S) (G : CompatiblePlumbingData cap S P),
      ∃ D : SameGGlobalPushOffData G, ∀ (h : ℂ → ℂ) (δ : ℂ),
        VariableFieldConstraints D h δ → Nonempty (VariablePushOffCollisionData D h δ)

end Poincare4D.ActualSameGVariablePushOffCollisions
#print axioms Poincare4D.ActualSameGVariablePushOffCollisions.variablePushOffCollisionsFromDataTarget
#print axioms Poincare4D.ActualSameGVariablePushOffCollisions.sameGVariablePushOffCollisionsTarget
