import WhiteheadLimitQuotient

/-! DS068 exact pending obligations: nullity of the images of the ORIGINAL
upperBox family under the ORIGINAL levelCollapse. No quotient, stage, metric,
or radial gap is replaced, and no shrinking/near-homeomorphism is assumed.
These Prop definitions are specifications only, not proofs or axioms.
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.BingShrinking.Whitehead.PrototypeQuotientNullityContract

open Set Metric Topology PrototypeLimitQuotientContract

/-- CP1: quotient diameters vanish uniformly by the original word length.
The original spatial stage is rotStage |v|, not rotStage (|v|+1). -/
def UniformUpperBoxNullityCheckpoint : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ v : List Bool, N ≤ v.length →
    ∀ x ∈ upperBox v, ∀ y ∈ upperBox v,
      dist (levelCollapse x) (levelCollapse y) < ε

/-- CP2: only finitely many ORIGINAL upper-box images can have diameter at
least any specified positive threshold. This is actual finite-large-elements
data, not a nullity premise supplied by a certificate. -/
def FiniteLargeUpperBoxesCheckpoint : Prop :=
  ∀ ε : ℝ, 0 < ε →
    {v : List Bool | ε ≤ Metric.diam (levelCollapse '' upperBox v)}.Finite

end Poincare4D.BingShrinking.Whitehead.PrototypeQuotientNullityContract
