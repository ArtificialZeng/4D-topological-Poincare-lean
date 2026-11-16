# GPL author report — partial delivery, stopped at explicit blockers

2026-11-14. Claude leads. No row-4 consumer target is proved by this scope.
The original Freedman/Poincaré theorem remains INCOMPLETE.

## Deliverable status

1. **SPEC written.** All six consumer groups are mapped to exact dimensions,
   smoothness/immersion requirements, fixed boundary neighbourhoods and ambient
   support. Native input producers and consumer-specific geometry are explicit.
2. **PARTIAL freeze.** `GPLStatements.lean` and `STATEMENT_FREEZE.sha256` freeze
   five closed Prop-valued definitions on explicit coordinate domains. Both
   statement and sanity modules compile. The full requested manifold existence
   layer is NOT frozen as a bounded provable layer: the coordinate disk target
   is OPEN, the based/relative and supported targets are OPEN, and native chart
   globalization is still missing. The coordinate disk target asserts finite
   transverse sheet-pair incidence; it does not assert avoidance of obstacle
   double-point values or construct native R2 records. No frozen scope outside
   this directory was changed.
3. **PARTIAL proof.** The independently bounded analytic part of loop avoidance
   is proved. The compact-support/based-relative part is not proved here.
4. **Local DAG and throwing audit delivered.** The audit is a self-audit of
   kernel declarations, not an independent mathematical review or acceptance.

## Exact results

Module `GPLAvoidance`, namespace `Poincare4D.GPL`:

* `translationAvoidanceTarget_holds`: for countable families of differentiable
  arc and two-dimensional parameter pieces in `ℂ×ℂ`, the entire bad difference
  union has `dimH ≤ 3`; for every ε>0 one vector of norm less than ε moves the
  union of all arc pieces off the union of all obstacle pieces. No compactness
  or convexity is required, and all domain endpoints are included.
* `freeLoopAvoidanceTarget_holds`: for a differentiable loop on the literal
  interval `[0,1]`, with equal endpoints, the explicit homotopy
  `a(s)+t•v` is jointly continuous on `[0,1]²`, consists of closed loops,
  displaces every point by less than ε for every t in `[0,1]`, and its terminal
  loop avoids the countable obstacle union. The base point moves. This is a
  separately named weaker result, not a proof of the frozen based loop target.

The decisive existing mathematics is GP-a's `family` from
`ArcAnnulusBadDifference`, author proof `110cc9b61`. The source read was in
Claude-Q's scope, SHA256
`3a558a13c502f95140de886e1e7ce6070e6bd7c8cc0499d255c582c4131ae4f3`.
The first existing `ArcAnnulusBadDifference.olean` in the configured search path
is in that same scope. Its object hash is recorded in `VERIFICATION.json`.
No supplier was rebuilt.

`GPLSanity` checks a literal compact-support identity isotopy, a stationary
loop `(0,1)` disjoint from the full flat two-plane, and an instance of the
proved producer with nonempty domains. The false `2+3>4` avoidance variant is
rejected for EVERY translation of two complementary explicit linear planes:
the common image point is `(0,v.2)`, with source parameters `-v.1` and `(0,v.2)`.
The two plane maps are formally smooth.

## Mathematical blocker

GP-a uses `1+2=3<4`. Disk-versus-surface transversality has `2+2=4`.
`DifferentiableOn.dimH_image_le` only supplies `dimH ≤ 4` in that case;
it cannot supply regular values. A relative Sard/regular-value theorem and
controlled chart globalization are missing. An ambient diffeomorphism also
preserves the rank and self-coincidence relation of the input map, so arbitrary
continuous null homotopies require separate relative smoothing and immersion
production. A ≤400-line proof plan for those steps is not justified by the
available machinery. The design does not hide them in an input certificate.

## Environment blocker and permitted stopping point

Probe `003-GPLStatementsProbe` tried importing `CutoffIsotopyMain` to reuse GP-b.
Lean failed before elaboration because
`DifferentialGeometry.Topology.Diffeomorph.Perturbation.olean` resolves to the
missing file under
`codex-desk/research/git_codex/actual_original_signed_corner_coordinates/supplier_overlay/`.
The complete absolute error is preserved in that probe log. This is a genuine
supplier-load failure, not a timeout or a failed mathematical proof. The user's
no-environment-edits/read-only boundaries prevent repairing it. The successful
freeze omits that import; no substitute unproved axiom was introduced.
The independently available GP-a work above was completed. Work now stops with
the supported and disk obligations open, without a question or new dispatch.

## Verification

All Lean was run only via the supplied `dev/probe/run.py` and
`environment/build.py` wrappers, with the configured official Lean 4.35.0,
240-second and 8-GiB caps. Probe logs and official source snapshots are retained.

| Official module | Receipt | Exit | Failed official attempts |
|---|---|---|---|
| GPLStatements | `build/GPLStatements-001.json` | 0 | 0 |
| GPLAvoidance | `build/GPLAvoidance-001.json` | 0 | 0 |
| GPLSanity | `build/GPLSanity-001.json` | 0 | 0 |
| GPLAudit | `build/GPLAudit-001.json` | 0 | 0 |

Every official build had a successful probe first. Statement probe 003 failed
on the supplier import; probe 004 passed after removing that unavailable
import. Avoidance probe 005 passed. Sanity probe 006 found elaboration errors;
007 passed after correction. Audit probe 008 rejected generated Prop-structure
projections under an overly broad statement gate; 009 passed after allowing
those generated projections while still auditing their closures. No official
strike was spent debugging these issues.

`GPLAudit` kernel-checks the two exact closed proved targets; requires the five
frozen targets to be Prop-valued definitions; rejects owned axioms, forbidden
safety modes and implementation overrides; and walks every owned declaration's
type/value, constructors and recursor rules, including private/generated names.
The throwing closure gate covers **44 owned declarations**, **40395 constants**,
and only `[propext, Quot.sound, Classical.choice]`. It also prevents silently
reporting a proof of one of the three OPEN targets. This is not an audit of
unused imported declarations, the full original theorem, or native geometry.

`VERIFICATION.json` records source/receipt/object hashes, source snapshot
consistency, frozen-source matching, the dependency object and wrapper hashes.
No network, sub-agents, Git mutations, installs, or writes outside this scope
were used. No publication or original-theorem completion is claimed.
