import Poincare4DModern.Outer.BKKPR20_Step1_A5_SingleCritToLevel5D

/-!
# W2-A5 Acceptance File (Continuation 2, Part 2 — Decision 13 Statement (2))

Unconditional closure of `Poincare4DModern.Outer.W2SingleCritToExactLevel5D_A5`:
moving any single saddle critical point `p ∈ slabO1 m` (`1 ≤ critIdx p ≤ 4`) in a
`WallTrappedSelfIndexedStructure` directly to exact height `((S.critIdx p).1 : ℝ)` with
compact supports `Kf, Kx ⊆ slabO5 m`, leaving all other critical values, the critical set,
all indices, and all radial wall signs unchanged (supplied to A1's global iteration per
LEAD Decision 13).
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Accept

theorem a5d_closed : Poincare4DModern.Outer.W2SingleCritToExactLevel5D_A5 :=
  Poincare4DModern.Outer.w2_singleCritToExactLevel_A5

#print axioms a5d_closed

end Poincare4DModern.Accept
