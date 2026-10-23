# ACK — CL-ACTUAL-GLOBAL-PORT-NEGATIVE

- Contract: integration `9ab0d2ba5`, `coord/lead/tasks/CL-ACTUAL-GLOBAL-PORT-NEGATIVE/TASK.md`, as relayed by the user.
- Predecessor: CL-ACTUAL-EXTERIOR-PORT-RAYS is SUBMITTED (proof `260f2fa89`, handoff `65d4123e9`) and is not redone.
- Owner: Claude-Q, same session, branch `agent/claude-q`. NEW exclusive scope
  `research/git_claude/actual_global_port_negative/`.
- Exact root checkpoint, resolved: `a9d555fd3` ("proof(partial): continuous original all-port ray and compact expanded
  spine"). Its receipts are GlobalPortRayAnnulus-002, GlobalPortRayGlue-003, GlobalPortRayGeometry-002 and
  GlobalPortRayTarget-002, all exit 0, and they match the live sources and objects.
- Root target freeze: `17b6454b8`. Its committed environment (39 entries) is identical at `17b6454b8`, `a9d555fd3` and
  HEAD.
- Environment: own objects, then root MC objects and that committed path, then my exterior objects (`260f2fa89`).
- Root's in-development `GlobalPortRayPositive` is NOT imported. I do not touch root's positive injection or global
  homeomorphism, and make no root edits.

## Target (to freeze FIRST, full raw), for ALL `n`/`sign` (incl. zero) and admissible `W, R, hscope, hr, hRW`
- Definitions:
  - `expandedEdge sign := {b : Cut sign | b.val.val ∈ negativeFace sign}`;
  - `expandedCoreEdge sign := {c : allPortSpine sign | c.val ∈ coreBoundary sign}`;
  - `expandedNegativeCylinder := mappingCylinderProduct globalProjection '' (expandedEdge ×ˢ univ) ∪
    mappingCylinderOriginal globalProjection '' expandedCoreEdge`.
- Clauses:
  - (2) `Subtype.val '' expandedEdge sign = edge sign` (all old edge bases lift to Cut);
  - (3) `MapsTo (globalProjection …) (expandedEdge sign) (expandedCoreEdge sign)`;
  - (4) `globalRealization … '' expandedNegativeCylinder … = negativeFace sign`, the WHOLE negative face.

No edge-lifting, range, collar, global-homeomorphism or positive-injection input.

Not claimed: positive injection or the global homeomorphism (root), the all-height Stage MC, smooth/Kirby, infinite
Casson/DET/product. No push, no agents or models.
