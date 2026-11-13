# LEAD-CX-STAGE-BASE-A14 — partial, blocked at smooth boundary charts

Claude leads. Original poincare_4d_topological and stageBaseTarget INCOMPLETE.
All writes are confined to this scope. No Git mutation, network, install,
environment edit, sub-agent, or external communication was used.

## Item status

1. **Statements frozen, raw-block scope.** PLAN.md and SBaseStatements.lean
   define exact named Props A4, A1, A1OutsideNormal, A1Plumbing, A1RootOuter,
   A1RootRim, A1Port, A1BlockFamily, and smaller A4ClosedCoordinates /
   A4ClosedGeometry. Domains are explicit, including normal-sheet points,
   phase/angular windows, bounded depth, concave plumbing and convex rim.
   The canonical blockFamily maps are carried into the raw block by blockPatch.
   Stage transport, closed-tube excision, non-root outer-face excision and base
   assembly remain with A5; these statements are not StageBase/SeamCollar terms.
   Frozen statement SHA256: `a6f05ffef85c3c232bdfafeb5d5af70d2f0eb437b9387ca6ca87bf0dc554d0d7`.
2. **A4 partial.** SBaseChild proves the exact frozen A4ClosedGeometry and
   A4ClosedCoordinates. SBaseChildOpen additionally proves a4_child_topology:
   the literal childCoord map is an open embedding on EVERY positive-depth
   phase window, retaining the CLOSED normal disk. It has the exact corrected
   mark at depth zero, agrees with the canonical outside block map at strict
   normal radius, and reads the child boundary as norm(zeta)=delta.
   Angular childChart construction, GoodChart and A1 normal-chart compatibility
   are UNPROVED; the full frozen A4 has no supplied inhabitant.
3. **A1 partial model geometry only.** SBaseBlockChartsPlumbing proves the
   advertised radial inverse, continuity of the radii, openness/nonemptiness of
   the explicit plumbing domains, positive-depth interior membership in radial
   form, and the precise two-sheet boundary iff height zero. No A1 stratum
   chart, pairwise compatible family or coverage theorem is supplied.
4. **Audit and handoff complete for delivered mathematics.** SBaseAudit checks
   exact child theorem types and the explicit topology/boundary statements,
   all owned mathematical constants (including generated constants and its
   exact-type witnesses), safety and implementation overrides. Its explicit
   type/body/constructor/recursor closure walk throws on unknown constants,
   unsafe/partial constants and nonstandard axioms. Final official output:
   99 owned constants, 57 theorems, closure 39523; exactly propext, Quot.sound,
   Classical.choice. It also verifies the statement SHA and that the full A4/A1
   targets remain named Prop definitions without direct owned inhabitants.

## Official evidence (Lean 4.35.0)

All commands use `python3 environment/build.py <Module>` with the prepared
240-second / 8-GiB watchdog. No dependency was rebuilt. All five exit **0**,
without warnings or watchdog kills:

| Module | Receipt | Exit |
|---|---|---|
| SBaseStatements | build/SBaseStatements-001.json | 0 |
| SBaseChild | build/SBaseChild-001.json | 0 |
| SBaseChildOpen | build/SBaseChildOpen-001.json | 0 |
| SBaseBlockChartsPlumbing | build/SBaseBlockChartsPlumbing-001.json | 0 |
| SBaseAudit | build/SBaseAudit-001.json | 0 |

`dev/SOURCE_RECEIPT_CHECK.json` records independent equality checks of current
sources, official source snapshots, objects, logs and environment hashes.
`dev/PROVENANCE.json` records the read leadership/design/review input hashes.
Only official build outputs are under build/; other evidence is under dev/.

## Probe accounting

All probes use `python3 dev/probe/run.py dev/probe/X.lean [X.olean]`.
The prepared import probe 001 passed. Lookup probes 002/003 failed on names
and were not proof evidence. Statement probes: 1 failed, 2 passed. Child:
3 failed, 1 passed. Plumbing: 2 failed, 1 passed. ChildOpen: 2 failed, 1 passed.
Audit: 1 failed, 2 passed. No official failure or probe/official strike cap.
The failed probe source snapshots and diagnostics are retained in dev/probe/runs/.

## Blocking proof obligation

The supplied positive-height AmbientPatch.half / halfChart constructors only
chart block interiors. A4 requires a half-space chart that reaches height zero,
with literal delta-minus-normal-radius and angular coordinates, and explicit
smooth transition proofs against A1 sheets. These boundary chart constructors
and contDiffGroupoid proofs were not obtained in this run. A1 requires the same
boundary-valued chart work at each stratum and the closed port overlap.
The supplied topological regular-cover theorem cannot discharge smoothness.
This is an unresolved proof obligation, not a refutation or an additional axiom.
See HANDOFF.md for the exact next construction and residual interfaces.
