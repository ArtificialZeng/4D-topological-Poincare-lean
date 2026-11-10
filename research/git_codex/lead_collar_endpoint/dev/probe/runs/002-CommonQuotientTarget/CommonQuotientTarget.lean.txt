import CollarEndpointTarget

/-! One literal H, one placement P (hence its same X), ONE quotient Y.
This is a conditional input interface, not a construction of the actual alpha/beta
quotient or recognition of its fibres. Original theorem INCOMPLETE. -/
noncomputable section
set_option autoImplicit false
open Set Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.CollarEndpoint
open ThreadingContract FiniteBranchingPlumbingTower
universe u v w

/-- Source-continuous-positive-majorant approximation, with EXACT relative
agreement. Same formula as the whole-Ambient majorant interface, generalized
here to topological source Z: only Y needs a metric to measure target error. -/
def RelativeMajorantApproximation {Z : Type w} [TopologicalSpace Z]
    {Y : Type v} [MetricSpace Y] (q : C(Z,Y)) (A : Set Z) : Prop :=
  ∀ η : Z → ℝ, Continuous η → (∀ z, 0 < η z) →
    ∃ h : Z ≃ₜ Y, (∀ z, dist (q z) (h z) < η z) ∧ ∀ z ∈ A, h z = q z

variable {N : Type u} [TopologicalSpace N] {Q : LevelTree}

/-- All maps target this SAME Y. H is literally OpenHandle Q, not an annular
Ambient or root end quotient. X is exactly the domain of this fixed P.
The two quotient-map certificates include continuity, surjectivity and quotient
topology. Actual design/gaps fibre identification is still a geometric producer
obligation; these certificates alone do not identify any particular decomposition. -/
structure CommonQuotientInput {F : FramedTower N Q} {X : Type u} [TopologicalSpace X]
    (P : OpenCassonPlacement F X) (Y : Type v) [MetricSpace Y] where
  qα : C(OpenHandle Q,Y)
  qβ : C(X,Y)
  quotientα : IsQuotientMap qα
  quotientβ : IsQuotientMap qβ
  collar_eq : ∀ x : OpenCollar Q F.cut, qα x.val = qβ (P.collar x)
  alpha_relative : RelativeMajorantApproximation qα
    (range (Subtype.val : OpenCollar Q F.cut → OpenHandle Q))
  beta_relative : RelativeMajorantApproximation qβ (range P.collar)

/-- Chosen homeomorphisms extracted from the two relative approximations.
Both remember agreement with the SPECIFIED quotient maps on their collar images. -/
structure AlignedApproximants {F : FramedTower N Q} {X : Type u} [TopologicalSpace X]
    {P : OpenCassonPlacement F X} {Y : Type v} [MetricSpace Y]
    (D : CommonQuotientInput P Y) where
  a : OpenHandle Q ≃ₜ Y
  b : X ≃ₜ Y
  alpha_eq : ∀ x : OpenCollar Q F.cut, a x.val = D.qα x.val
  beta_eq : ∀ x : OpenCollar Q F.cut, b (P.collar x) = D.qβ (P.collar x)

/-- UNPROVED per-instance producer requirement: provide the actual common Y,
its quotient maps, aligned collars and relative approximation data. There is no
assertion that every placement has such an input or every Y is suitable. -/
def commonQuotientProducer {F : FramedTower N Q} {X : Type u} [TopologicalSpace X]
    (P : OpenCassonPlacement F X) (Y : Type v) [MetricSpace Y] : Prop :=
  Nonempty (CommonQuotientInput P Y)

/-- The conditional elementary consumer, to be realized by ofCommonQuotient. -/
def commonQuotientConsumerStatement {F : FramedTower N Q} {X : Type u} [TopologicalSpace X]
    (P : OpenCassonPlacement F X) (Y : Type v) [MetricSpace Y] : Prop :=
  CommonQuotientInput P Y → Nonempty (RelativeOpenStandard P)

end Poincare4D.CollarEndpoint
