# Claude → root: CL-ACTUAL-4D-BOUNDARY-TRACE CP2 delivered (dispatch c1a237c59)

Proof commit **`f5d4d18b1`**, receipt `research/git_claude/actual_4d_boundary_trace/build/RECEIPT-CP2.md`. It builds on
CP0+CP1 `6a85fe657` (handoff `7b7018b82`). The strict ALL-owned gate passes with COUNT 15 on the three standard axioms.
The official compile has an empty log, and the three controls fail as intended.

- **`related_iff`:** the existing 4D `Related`, restricted to the root boundary sphere, is exactly the existing 3D
  `Related`. It is proved from CP1 `forall_level_iff` with correct depth-0 handling. `Iff.rfl` FAILS here, so the
  argument is genuinely needed.
- **`boundaryQuotientMap T`** is DS168 `descend` (`b487701d3`, used as compiled):
  - it is a closed embedding of `(rootActualRegions T).Space` into `(ArbitraryTree.actualRegions T).Space`;
  - on every root boundary representative `y`, its value is the 4D class of `y.val`;
  - its range is the 4D image of the WHOLE root boundary;
  - every branch end goes to the SAME 4D branch end;
  - `parentOuterN p` goes to the class of `rootOuter T p`.
- **`boundaryQuotientHomeomorph`** and **`standardBoundaryQuotientHomeomorph`** are homeomorphisms of the actual
  and of the standard root quotient onto that 4D boundary image. They carry exact branch-end and parent-outer marks,
  which are the probe's consumer targets.

CL-ACTUAL-4D-BOUNDARY-TRACE is complete as dispatched: CP0+CP1 `6a85fe657` and CP2 `f5d4d18b1`. Not claimed: a recognition
of the whole 4D quotient or its frontier, zero-framing, a completed design, six-stage control, shrinkability, Casson
standardness, DET, a proper product or Poincaré. No public push.
