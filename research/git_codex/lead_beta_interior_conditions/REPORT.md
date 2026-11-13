# Result

PARTIAL / BLOCKED on the full six-clause classification. Two unconditional
clauses are proved for every supplied B, r, X, m, q and the exact model equation:
`interior_surjective` and `interior_open_source`. Source openness needs no r, q,
or model equation. `interior_quotient` additionally proves that q has the actual
quotient topology.

The remaining four full-field clauses are unresolved, not disproved. No honest
`SBDefiningData` counterexample is claimed. The original theorem
`poincare_4d_topological` remains INCOMPLETE.

# Files and exact scope

- `source/BetaIntFromFields.lean`: raw attaching singleton theorem, closed
  attaching image, source openness, quotient certificate, and surjectivity.
- `source/BetaIntFieldsTarget.lean`: two-field `BetaInteriorGeometry B`, all six
  conditional clauses, the requested `interiorConditions_of_geometry`, its
  converse, and `geometry_iff_interiorConditions`. A stronger optional supplier
  is properness plus disjointness of the negative face and support.
- `source/BetaIntCounter.lean`: abstract metric quotient examples only. The map
  `Real.toNNReal : ℝ → NNReal`, with U = (-∞,0), is a continuous quotient map
  with open source U; it is not proper, its image U is not open, U is not
  saturated, and its complement is not regular. A constant map from
  `unitInterval` to Unit is proper and quotient with an open chosen U but has
  a nonregular complement. Neither example has the full BetaPresentation data.
- `source/BetaIntAudit.lean`: throwing type, provenance, all-owned safety/std3,
  and explicit transitive constant-closure gate.

The two residual fields are necessary and sufficient for the requested
conditions. Global minimality relative to the *entire* BetaPresentation field
list has not been established: no non-implication claim is inferred from a
missing lemma. See `PLAN.md` for the clause-by-clause ledger and blocker.

# Official validation

Commands, all run in this scope using the supplied unchanged runner:

| Command | Receipt | Exit |
|---|---|---|
| `python3 environment/build.py BetaIntFromFields` | `build/BetaIntFromFields-001.json` | 0 |
| `python3 environment/build.py BetaIntFieldsTarget` | `build/BetaIntFieldsTarget-001.json` | 0 |
| `python3 environment/build.py BetaIntCounter` | `build/BetaIntCounter-001.json` | 0 |
| `python3 environment/build.py BetaIntAudit` | `build/BetaIntAudit-001.json` | 0 |

No failed official builds or watchdog kills. The supplied Lean executable is
Lean 4.35.0; the existing environment enforces 240 seconds / 8 GiB per module.
Receipts contain exact source, snapshot, log, environment, and object hashes.
`VERIFICATION.json` records the frozen source/receipt hashes and probe ledger.
Probe outputs are development evidence only, not official receipts.

The audit checks the exact types of both unconditional clause theorems, the
consumer, and its equivalence; it logs every owned declaration's type. It also
checks upstream declaration provenance for `BetaPresentation`,
`SBDefiningData`, and `InteriorConditions`. It checks all 53 owned declarations,
including private/generated names and four type witnesses, for safety,
nonpartiality, absence of implementedBy, and permitted axioms. Its separate
constant walk follows types, definition/theorem/opaque bodies, and recursor
right-hand sides, throwing on every unknown constant and any nonstandard
axiom. Closure: 42,513 constants. Axioms: exactly `propext`,
`Classical.choice`, `Quot.sound`.

No forbidden proof placeholders were written in source. Elaboration failures
in archived probes are failed development attempts, not accepted declarations.
All writes stayed inside this scope. Environment and dependency files were
read-only. No Git command, network call, subagent, install, or session control
was used. No independent peer audit or integration is claimed.
