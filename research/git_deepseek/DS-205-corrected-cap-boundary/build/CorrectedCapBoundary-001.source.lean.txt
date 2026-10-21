import CorrectedCapBoundaryTarget

/-!
# DS205: the exact whole corrected-cap boundary law

The proof is a thin consumer of the already compiled actual theorem
`Poincare4D.ActualBoundaryTrace.cap_mem_boundary_iff` (Claude's
CL-ACTUAL-4D-BOUNDARY-TRACE CP0), which states, for the same existing
`ArbitraryTree.cap`,

```
cap sign k q x ∈ boundarySet n ↔ x ∈ range (cofaceParam q).
```

The literal `boundarySet n` unfolds to the first coordinate norm being
`FiniteKinkPorts.outerRadius n` or the second coordinate norm being
`normalRadius`.  The remaining elementary equivalence is exactly that the
range of `cofaceParam q` is the child normal circle: the forward direction is
`cofaceParam_normal`, and the reverse direction is
`mem_range_cofaceParam_of_normal`.  Thus the entire closed cap law is consumed,
not reproved; in particular no finite-pair, design, infinite quotient or
parent-block theorem is duplicated here.
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.CorrectedCapBoundary

open GlobalSelfPlumbing (Plane normalRadius)
open CassonDesignRealization.ArbitraryFinite (CompactHandle)
open CassonDesignRealization.ArbitraryTree (cap)

/-- DS205: the physical boundary of the whole existing corrected cap is
exactly the child's normal circle, for every parent kink count, sign, cap and
child base radius. -/
theorem cap_boundary (n : Nat) (sign : Fin n → Bool) (k : Fin n) (q : Nat) (x : CompactHandle q) :
    (‖((cap sign k q x).1 : Plane)‖ = FiniteKinkPorts.outerRadius n ∨
      ‖((cap sign k q x).2 : Plane)‖ = normalRadius) ↔
    ‖(x.2 : Plane)‖ = normalRadius := by
  have h := Poincare4D.ActualBoundaryTrace.cap_mem_boundary_iff sign k q x
  have hrange : x ∈ Set.range (Poincare4D.ActualSignedRamifiedDesignBridge.cofaceParam q) ↔
      ‖(x.2 : Plane)‖ = normalRadius := by
    constructor
    · rintro ⟨a, rfl⟩
      exact Poincare4D.ActualMultiChildFramed.cofaceParam_normal q a
    · exact Poincare4D.ActualBoundaryTrace.mem_range_cofaceParam_of_normal x
  simpa [Poincare4D.ActualSignedRamifiedDesignBridge.boundarySet] using h.trans hrange

end Poincare4D.CorrectedCapBoundary
