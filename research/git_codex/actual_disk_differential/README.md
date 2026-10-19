# Actual disk differential comparison

Task CX-ACTUAL-DISK-DIFFERENTIAL. Owner Codex child actual_boundary_rlp.
Exclusive scope: this directory. Status: AUTHOR_COMPILED; independent assembled milestone review pending.

Exact target, before implementation:

```lean
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
theorem actual_unitDisk_differential_homotopy_equivalence
    (h4 : Module.finrank ℝ E = 4) :
  ∃ r : LashofFormalGermSSet.formal (E := E) E E (Metric.closedBall 0 1) ⟶
      LashofRegularGermSSet.regular E E (Metric.closedBall 0 1),
    Nonempty (SSet.Homotopy
      (LashofFormalGermSSet.differential (E := E) E E (Metric.closedBall 0 1) ≫ r)
      (𝟙 _)) ∧
    Nonempty (SSet.Homotopy
      (r ≫ LashofFormalGermSSet.differential (E := E) E E (Metric.closedBall 0 1))
      (𝟙 _))
```

The spaces and differential are the original actual regular/formal spatial
germ constructions over the whole unit disk. The inner-product hypotheses
are those of the existing point differential comparison; the intended
Euclidean four-dimensional application satisfies them. No desired
comparison, local extension, RLP, or replacement-family hypothesis is added.
This remains a local disk comparison, not the global smoothing theorem.

Sources: Lashof's original germ-comparison framework (Aarhus notes pp.292–294);
the elementary homotopy-inverse diagram chase uses the actual restriction
square. Dependencies: actual regular restriction equivalence 77d2532b,
formal compact-convex restriction 56c034be, Euclidean point differential
equivalence 2a528306 (the antecedent of the general source theorem 1e8fab21),
and the literal differential/restriction
commutation theorem in RegularDifferential.lean. Existing compiled banks are
reused, not repeatedly audited or rebuilt.

## Actual verification

- HomotopySquareComparison-002: official Lean 4.35.0 exit0, zero warnings,
  all three public declarations standard three axioms only.
- ActualDiskDifferential-002: official Lean 4.35.0 exit0, zero warnings,
  terminal theorem standard three axioms only.
- E4Instantiation-001: the exact intended `EuclideanSpace ℝ (Fin 4)` application
  compiled exit0 with finrank discharged by simp; this is a verification
  example, not additional mathematical credit. Printed full signature has
  precisely the stated assumptions.
- No unchanged dependency bank was rebuilt. The terminal retains actual
  formal and regular germ objects and actual differential. Its inverse is
  constructed as formal restriction, point inverse, regular extension.
- Global smoothing / full relative handles / DET / recognition remain open
  formalization dependencies. The original project is not thereby complete.
