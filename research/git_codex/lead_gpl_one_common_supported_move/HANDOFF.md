# One actual common supported Sard move

Author packet for base `e3126f342684cfc0395cdb8e63dab51ee8454113`. The original
capture package is pinned to its author objects and to the sources and
receipts integrated at `75603e1dbe`. The original GPL suppliers are pinned
to their round-15 sources, receipts and objects. The source bindings are in
`environment/ORIGINAL-BINDINGS.json`.

`Poincare4D.GPL.Global.oneCommonNative_holds` starts from the original
`Problem D S T`, a movable incidence in both original windows and `ε > 0`.
It supplies `C : CommonCapture P x`, one `W : OneCommonMove C ε`, and native
`TransverseAt W.immersion T a b` for every genuine terminal incidence in
`C.moveNeighborhood W.r`.

- The inner, cutoff-one and support radii are `r`, `2r` and `4r` in the
  original common chart. The larger closed ball lies in the chart target,
  and its inverse image lies in the original movable region and within
  metric distance `C.η` from `x`. The compact chart-inverse modulus and the
  small vector give forward and inverse metric bounds at every time.
- `GPLSharedSard` extracts nullity of the open-domain critical values,
  takes their union over the finite pairs of actual captured indices, and
  chooses one common vector. The smooth normalized differences on
  `ρ(F_i z) > 0` and the cutoff derivative identity give common-chart rank
  for each active pair with the same `ρ` and `v`.
- `oneCommonMove_holds` builds the actual smooth supported ambient family
  and its joint literal lift to the original carrier, then transports the
  first immersion on its original source. Each true terminal hit in the
  inner neighborhood puts the old first endpoint in the cutoff-one ball.
  The original capture endpoint theorem yields both original source points
  in the same captured families and the proof retains their actual
  terminal-coordinate germs.
- `OneCommonMove.transverseAt` differentiates the native inverse transition
  identities on open overlaps in both directions. The chain rule expresses
  the two native derivatives using their source transitions and the same
  ambient transition. Their bijective transition derivatives transfer the
  common-chart coprod rank to the native determinant.

Finite-cover induction, stability on other pieces, the global GPL output,
and the original four-dimensional topological Poincaré theorem remain open.

## Compiler and audit evidence

The official Lean 4.35.0 final receipts are under `build/` for
`GPLOneCommonStatements-001`, `GPLSharedSard-001`, `GPLOneCommonMove-001`,
`GPLNativeMoveTransfer-002` and `GPLOneCommonAudit-001`. Each has matching
source, snapshot and object hashes, exit 0 and a 240 s wall guard with
`-M 8192` and 8,000,000 heartbeats. The audit checks exact target types,
actual uses and the safety and axiom closure for all 66 owned declarations
(49,730 declarations reached). Both theorem roots use exactly
`propext`, `Classical.choice` and `Quot.sound`.

Git staging was blocked when the sandbox denied creation of the linked
worktree's `index.lock`. The source, objects and evidence are present as an
uncommitted handoff in this scope.
