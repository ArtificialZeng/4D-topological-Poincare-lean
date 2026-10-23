# ACK — CL-ACTUAL-EXTERIOR-PORT-RAYS

- Contract: integration `49f4cd92a`, `coord/lead/tasks/CL-ACTUAL-EXTERIOR-PORT-RAYS/TASK.md`, as relayed by the user.
- Predecessor: CL-ACTUAL-MULTIPORT-ANNULAR-COVER is received (proof `f8e988d4f`, handoff `a2c396dce`) and is not redone.
- Owner: Claude-Q, same session, branch `agent/claude-q`. NEW exclusive scope `research/git_claude/actual_exterior_port_rays/`.
- Suppliers are read-only and pinned:
  - root local rays `ed9cc6236` (handoff `b35be6827`): `OriginalPortRay`, `…Boundary`, `…Avoidance`, `…Positive`,
    `…AllPorts`, `…Negative`; their latest receipts match the live sources and objects;
  - square `f1a2c6b0b`; my retiming `35ac5dce3`; my annular cover `f8e988d4f`.
- Environment: own objects, then root's COMMITTED MC environment (38 entries, root MC objects first, retiming path
  included), then my annular objects.
- Root's live `GlobalPortRayTarget`, the glued map, is NOT imported and NOT implemented here. No root edits.

## Target (to freeze FIRST, full raw), for ALL `n`/`sign` (incl. `n = 0`) and admissible radii
1. Exterior avoidance: `b ∈ exterior → blockRay sign (b, toUnit t) ∉ allPortSpine sign`.
2. Coverage: `x ∉ allPortSpine →` (an exterior old ray hits `x`) `∨` (some `positivePortRay … k p = x`).
3. Exact collision, pointwise: `blockRay (b, toUnit s) = positivePortRay … (z,(θ,(u,t)))` with `b ∈ exterior`
   implies `u = 1 ∧ s = t ∧ b = widePositiveChart … (z, normalPoint … θ 1)`.
4. Negative edge in exterior: `b.val ∈ negativeFace sign → b ∈ exterior`.

No cover, injection, avoidance or collision input; each of these is an output.

Not claimed: the continuous global glued map (root), the full Stage MC, 4.3, infinite Casson, DET, the product. No push,
no agents or models.
