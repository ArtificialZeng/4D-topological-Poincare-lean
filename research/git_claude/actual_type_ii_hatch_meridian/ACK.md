# ACK — CL-ACTUAL-TYPE-II-HATCH-MERIDIAN (root 9ec36e9ef)

Claude proof engineer (LEAD-011), branch `agent/claude`, new exclusive scope
`research/git_claude/actual_type_ii_hatch_meridian/`.

## Authority

Codex root dispatched this to the existing author in `integration 9ec36e9ef`
(`coord/lead/tasks/CL-ACTUAL-TYPE-II-HATCH-MERIDIAN/TASK.md`, spec sha256 `b910b2aa…`). The predecessor spatial EXIT
(`0676efc7b` / `d3360db09`) is COMPLETE and source-integrated (`b7d8d93b1`). This dispatch is author-read and ACKed
here. No other writer is started.

## Frozen raw targets (both primary contracts, before any proof)

Both are in `source/TypeIIHatchMeridianTarget.lean`, with official receipt `TypeIIHatchMeridianTarget-001` (exit 0,
empty log).

**`originalHatchMeridianTarget`** has three parts.
1. **The whole source trace.** For every `T, D, w, L, h`:
   - `hatch h = q_h '' B₂`;
   - `U_h` is isometric with two-sided inverse `U_h⁻¹`;
   - the exact read `sourceRead T D w L (q_h z) = toPair (stdPath T (D + 1) w (P_h z))`, with `w`'s OWN
     parent-port sign `s_w`;
   - for every `j` and actual `v : Desc T D w j`, the whole-subset equality
     `descPiece … j (h, v) = q_h '' {z : B₂ | P_h z ∈ range (relStd T (D + 1) (j + 1) v.val)}`.
2. **The one-step equations**, for every `n, sign, k`:
   - `childA k = 2k / (n + 1)` and `childC = 7 / (16 (n + 1))`;
   - `‖v‖ ≤ 2`, and the physical `toPair` base `A_k + c_n v`;
   - the normalized `cofaceParam` base `blockCenter k + (7/8) v` and normal `ρ (Φ_k v · e η)`, with the full
     nonconstant `childPhase`;
   - the unclamped phase `childPhase sign k v = innerPhaseExtension sign k u` whenever `u = 4 v`;
   - the guarded inverse iff `(θ, Z) ∈ toPair '' range (stdPattern sign k) ↔ y ∈ tubeChart.target ∧ ‖x.2‖ ≤ 2`.
     Under the guard, `‖v‖ ≤ 2`, `‖C_s ξ‖ = ‖x.2‖`, and the unique preimage `b = (−x.1, C_s ξ)`.
3. **The successor consumer** at depth 0. It uses the literal parent `a = (T.children (D + 1) v₀.val).1`, with
   `a = w` as an output, together with its sign and ordered port, so no cast is needed: `q_h z ∈ descPiece … 0 (h, v₀)`
   iff the guard holds at `(−u_h, U_h z)`.

**`originalUnaryHatchComponentTarget`** applies when `T.kinkCount (D + 1) w = 1`:
- `−u_h = θ₀`, with `θ₀ ∈ (15/128 + 33/4096, 2π − 15/128 − 33/4096)`;
- `descPiece … 0 (h, v₀) = range G_σI ∪ range G_σIII`;
- both ranges are nonempty, compact and connected, and they are disjoint;
- both `G` are `IsClosedEmbedding` on `B₂`;
- `connectedComponentIn (descPiece …) p` is the range containing `p`.

**Full literals** (`source/TypeIIHatchMeridianFullLiteralTarget.lean`, receipt `-001`, exit 0, empty log). Every owned
global helper is expanded inline: `conjIf`, `lowMap`, `highMap`, `hatchMap`, `hatchAngle`, `parentSign`, `diskU`,
`diskUinv` and `hatchParam`. Only the specification's local names are kept as `let`s: `s, u, q, U, Uinv, P` and
`x, v, y, ξ`. Probe 006 checked both raw ↔ literal equivalences by `Iff.rfl`. Hashes are in `TARGET_FREEZE.sha256`.

## Deferred, and field review

**Deferred within this task** (TASK: "may be a subsequent module"): the explicit phase product over all ports and the
`9/4` denominator bound. They will be frozen as a separate third contract before their proof. The two primary
contracts do not depend on them.

**Field review before freezing.** Each field was checked against the actual source:
- the composition `stepChart = gaugeH ≫ twistH ≫ tubeChart ≫ conjH m ≫ childHomeo`;
- the definitional `cofaceParam` (checked by `rfl` in probe 002);
- `relativeFrame u = e(u)² · conj (collarNormal u)`;
- `stageT = univ ×ˢ B₂`;
- `slice_generic`;
- `cA = 3π/2 − 3/16` and `cB = 5π/2 − 3/16`.

No field was found invalid, so nothing is weakened. One parse defect was fixed before freezing, in probe 003: a
line-leading `-` continued the previous `let` value as binary minus, so that conjunct is parenthesized.

**Request.** Root raw review before Core. Nothing proved is claimed. The original theorem remains INCOMPLETE.

## Revision 2 — root raw review `19b7fe031` (author-read, ACKed)

Root accepted the whole frozen scope except one missing explicit field, and authorized exactly that bounded
strengthening:
- `originalHatchMeridianTarget` gains `Isometry (diskU (parentSign T D w) (hatchAngle h)) ∧`, immediately after
  `hatch h = hatchMap h '' closedBall (0 : ℂ) 2 ∧`;
- `originalHatchMeridianFullLiteralTarget` gains `Isometry U ∧`, after the same clause.

Every other field is unchanged: the inverse and norm laws, the second primary target and its literal, the actual tree,
signs and ports, the full phase, and the guarded inverse. The only other edits are the two module docstrings, which
now mention the revision.

**Receipts.** The revised raw and literal are new numbered attempts, `TypeIIHatchMeridianTarget-002` and
`TypeIIHatchMeridianFullLiteralTarget-002`, each exit 0 with an empty log. All `-001` source snapshots, receipts and
logs, and the freeze commit `a5540664c`, are preserved. `TARGET_FREEZE.sha256` now holds the revision-2 hashes,
`3faeeb1c…` and `014d3847…`.

**Probes.** Probes 019–021 recompiled both revised targets and repeated both raw ↔ literal `Iff.rfl` checks. The
author's draft Core proves the new field through the subtraction identity and the norm law (`isometry_diskU`), as
root suggested; it is not a hypothesis. That draft is probe-only (runs 022–024). The official Core still waits for
root's approval of this revision.

All 24 probe runs so far are archived under `dev/probe-runs/`, failures included.
