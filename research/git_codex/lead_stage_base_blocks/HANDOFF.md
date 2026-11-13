# LEAD-CX-STAGE-BASE-A14 — BLOCKED / partial delivery

Claude retains leadership. No new dispatch or change of route is requested.
The original theorem, stageBaseTarget, full A4 and full A1 remain OPEN.
Stopping at the unresolved boundary-chart proof under the non-interactive policy.

## Ready to reuse

- SBaseStatements: compiled/frozen exact raw-block targets; SHA in
  STATEMENT_FREEZE.sha256. No target file outside this scope changed.
- Poincare4D.SBase.a4_closed_geometry : A4ClosedGeometry (SBaseChild).
- Poincare4D.SBase.a4_closed_coordinates : A4ClosedCoordinates (SBaseChild).
- Poincare4D.SBase.a4_child_topology (SBaseChildOpen): forall finite signs and
  delta>0, epsilon=min(delta/2,1/32), a literal childCoord-valued map, positive
  depth open embeddings on every phase window INCLUDING norm(zeta)=delta,
  exact corrected-mark trace at depth zero, strict-radius canonical chart
  agreement, and child boundary iff norm(zeta)=delta.
- SBaseBlockChartsPlumbing: exact collarRadialInv inverse, explicit plumbing
  domain openness/nonemptiness and two-sheet boundary iff D=0.

All FIVE official modules, including SBaseAudit, exit 0 without warnings.
Receipts: build/SBaseStatements-001.json, SBaseChild-001.json,
SBaseChildOpen-001.json, SBaseBlockChartsPlumbing-001.json, SBaseAudit-001.json.
Audit: 99 owned constants; 57 theorems; closure 39523; only propext,
Quot.sound and Classical.choice. It throws on unknown closure constants.
Current source/snapshot/object/log/environment hashes were checked against
receipts; see dev/SOURCE_RECEIPT_CHECK.json. Full report: REPORT.md.

## Exact blocker and next proof

A4's final angular-sheet conjunct remains unproved. Construct a chart with
explicit half-space target

  u0 < delta,
  |u1-tau0| < 1/4,
  0 < u2 < epsilon,
  |u3-theta0| < pi

(where H4 already supplies u0>=0), whose inverse is childMap at

  q = (Complex.mk u1 u2, (delta-u0) * exp(i*u3)).

The raw positive-depth open embedding is childMap_open, so the remaining
chart topology can be reduced to the polar disk chart. A source candidate is
Poincare4D.PlumbingCorner.radialWindow in the read-only supplier
stable435/formal/Poincare4D/PlumbingRadialWindow.lean: it takes a nonnegative
radial deficit and the full (-pi,pi) angle window into the closed disk as an
open embedding. This supplier was READ, not copied, rebuilt or imported here.
The inverse must evaluate exactly as frozen childChart_apply, and its source
must be exactly the image of childPiece intersect phaseWindow.

Then prove GoodChart and Compat with every NormalChart. On an angular overlap,
the forward transition to an A1 normal chart has coordinates

  normal height = (normalRadius/delta) * u0,
  base = (outerRadius-u2) * exp(2*pi*i*u1),
  normal angle = 2*pi*twist*u1 + u3

with the locally constant integer branch adjustment for the chosen normal
angle window. These formulas are guidance, NOT compiled transition proofs.
Interior-only AmbientPatch.half has strictly positive height and cannot be
substituted for the required boundary chart. No claim of childChart_base is
made from canonical compatibility alone.

A1: all six target Props remain uninhabited. The plumbing support is radial
model geometry only, not an OpenPartialHomeomorph. Outside normal, root outer,
convex rim and port charts still require construction plus GoodChart; the
family also needs pairwise Compat and actual literal boundary coverage.
The coverage source named FiniteBoundaryRegularCover.lean actually exports
ActualFiniteBoundaryRegularCover.every_original_boundary_point, and proves
coverage by topological charts plus closed ports, not the smooth atlas.
A5 must still carry raw-block results to Stage and excise closed tubes and
non-root outer faces. No StageBase or SeamCollar value is supplied.

## Proof search accounting

No failed official builds. Failed probes: Statements 1; Child 3; ChildOpen 2;
Plumbing 2; Audit 1; separate lookups 2. All below the caps; final probes passed.
No live compiler remains. Preserve all local source and archived probes.
