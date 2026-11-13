# Local admissible collar — author report

Status **DONE for the conditional local row-8 task**. Claude leads.
The original `poincare_4d_topological` remains **INCOMPLETE**.

## Exact proved statement

`Poincare4D.LocalCollar.localCollarTarget_holds` proves the frozen statement
in `source/LocalCollarTarget.lean`:

```lean
∀ (Q : LevelTree) (G : GeometricTower Q 5) (S : SourcePlacement G)
  (_R : SourceRootChart S),
  ∃ cut : ℝ, ∃ C : AdmissibleCollar Q cut, Nonempty (CollarLift C S)
```

`SourceRootChart.admissible`, `.lift` and `.controlled` give explicit chosen
data, with no independent reselection of source, cut or collar. The closed and
open containment consequences are `.closed_same_source` and `.open_same_source`;
`.closed_lift_eq` and `.restriction_lift_eq` expose the pointwise lift equations.
The full closed-root equality and open-root equation are proved in the R3
`AdmissibleCollar.root_eq` and `CollarLift.root_eq` fields. The R3 record types
are imported unchanged.

The chart input is an open partial homeomorphism from `FullHandle Q` to the
same `S.defining.K`. Its source includes every closed root point. It agrees
with a supplied closed root parametrization whose composite with `S.intoTower`
is the actual finite `rootMark Q 5`. Its positive-frontier preimage on the
chart source is exactly the normal boundary. These are strong, explicit local
geometric hypotheses; constructing them in the actual controlled limit is
upstream work. There is no input collar, cut, admissibility witness, uniform
shell, lift or target-existence field. No smooth/differentiable chart or actual
corner-rounding theorem is claimed here.

`standardRootChart Q` genuinely instantiates the local coordinate structure:
identity chart on the standard product handle, literal normal face and
`standardMark`. It is unconditional in Q. This witnesses the local chart
structure only; no instance of the complete geometric `SourceRootChart S` or
`SourcePlacement G` is asserted.

## Construction

The compact complement of the chart source has radial maximum strictly less
than `outerRadius`; a point at the outer radius would be in the supplied root.
The empty-complement case is handled separately. Hence a positive closedCut
exists with the entire closed shell inside the chart source. The open cut is
the midpoint of closedCut and outerRadius, so closedCut < cut < outerRadius.

Restrict the chart to the closed shell and compose with `S.intoTower`. This
gives an embedded closed frame in the same source. If a frame point meets the
old physical boundary, `S.boundary_meet` forces it onto the root; this proves
the R3 no-extra-boundary-contact condition. Restricting to the open normal
disk avoids the positive frontier by the supplied face-coordinate equation.
This yields the retained collar with both embeddings and exact restriction,
closed-lift and open-root equations.

The construction provides the entire `OpenCollar Q cut`, for all open normal
coordinates. It makes no additional normal-window restriction. The existing
`ControlledSBPlacement.toPlacement` therefore applies to `.controlled` when
the independent raw comparison and exact prescribed-frame agreement at that
same cut are supplied. The imported collar endpoint still requires its own
full-collar normalization/extension or common-quotient input. No row-10
normalization or automatic collar uniqueness is inferred.

## Official evidence and audit

Every module was probed first and officially compiled before its successor.
Only the supplied Lean 4.35.0 runners were used, with unchanged 240 s / 8 GiB
caps. All five official builds exited 0:

| Module | Receipt | Exit | Failed official builds | Failed probes |
|---|---|---:|---:|---:|
| LocalCollarTarget | build/LocalCollarTarget-001.json | 0 | 0 | 0 |
| StandardRootChart | build/StandardRootChart-001.json | 0 | 0 | 0 |
| RootChartRoom | build/RootChartRoom-001.json | 0 | 0 | 1 |
| LocalAdmissibleCollar | build/LocalAdmissibleCollar-001.json | 0 | 0 | 2 |
| AuditLocalCollar | build/AuditLocalCollar-001.json | 0 | 0 | 0 |

Failed probes are preserved in runs004,006,007. They concern a lemma spelling,
subtype coercion inference, composition order and dependent rewriting; all
were corrected before official builds. No watchdog kills or official failures.

The official throwing audit checks the frozen target body and terminal type,
the model-instance type, admissible/lift/controlled producer types and both
explicit lift-equation types. It enumerates all **77** owned constants,
including generated declarations, rejecting axioms, unsafe/partial constants
and implementation substitution, and checking standard-three axiom closure
for each. Its explicit union closure walk starts at every owned root and
visits **81,365** constants, throwing on every unknown name and inspecting
types, bodies (including opaque), inductive constructors and recursor rules.
Unsafe/partial constants and nonstandard axioms are rejected throughout the
closure. Implementation metadata is rejected on owned roots; imported core
implementation metadata is not treated as a new authored declaration.

Audit output: `LOCAL_COLLAR_EXACT_TYPES_OWNED_SAFE_STD3_PASS roots=77` and
`LOCAL_COLLAR_UNKNOWN_CLOSURE_PASS constants=81365 axioms=3`.
The only closure axioms are `propext`, `Classical.choice`, `Quot.sound`.

The frozen target SHA256 is
`ce43100ee00da3b0f6a117f04f8e5c8e4ddf3138e22e1eef02ac9ff761f46cd0`.
`TARGET_FREEZE.sha256` still verifies. `SHA256SUMS` binds all created source,
probe archives, objects, official snapshots/logs/receipts and handoff files;
the manifest itself is excluded to avoid self-reference. The prepared
environment, prepared import probe/run001 and imported dependencies were not
modified. Imported dependency sources were not freshly rebuilt in this task;
the gate checks the actual imported compiled constant closure.

## Remaining scope

This does not prove universal `admissibleCollarTarget` from an arbitrary
`GeometricTower`. It proves its local conditional producer from a supplied
source and explicit root coordinates. Full rows 5–7, the controlled source and
its root charts, prescribed-frame provenance, raw comparisons, global Theorem
5.1, row-10 normalization and the original Poincare theorem remain open.
There was no network, install, subagent, environment edit or Git state change.
