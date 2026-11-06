import TypeIILimitGeometry
import TypeIILimitGeometryFullLiteralTarget

/-!
# CL-ACTUAL-TYPE-II-DESCENDANT-LIMIT-GEOMETRY: the complete literal contract

`limitGeometryFullLiteral_holds` is `limitGeometry_holds`. The full literal differs from the raw only by the inlined
`StageInv` and transition clauses, which unfold definitionally.
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.ActualTypeIILimitGeometry

/-- **The complete literal contract** (frozen `limitGeometryFullLiteralTarget`). -/
theorem limitGeometryFullLiteral_holds : limitGeometryFullLiteralTarget := by
  intro T D w e ε hε
  exact limitGeometry_holds T D w e ε hε

end Poincare4D.ActualTypeIILimitGeometry
