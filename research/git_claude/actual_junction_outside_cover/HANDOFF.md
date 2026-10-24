# HANDOFF: CL-RESUME-JUNCTION-OUTSIDE-COVER

Claude-Q, branch `agent/claude-q`, scope `research/git_claude/actual_junction_outside_cover/`. Not pushed. Commit author: `Claude proof engineer <claude@local.invalid>`.

## Commits

- ACK: `1ca0630a0`.
- Freeze: `850f7ccf9`.
- Proof: `71c98891c`.

## For root

- **LEAN_PATH.** Prepend `research/git_claude/actual_junction_outside_cover/objects` to my committed `actual_compact_chart_piece_cover` LEAN_PATH. This is exactly `environment/environment.json`, and its tail is your committed `actual_local_track_branch_readout` path.
- **Imports and names.** `import JunctionOutside`, then use `Poincare4D.ActualJunctionOutsideCover`:
  - `junctionOutsideCoverTarget_holds`: the frozen target. Per `T hT w j` it gives `δ = jEta T w j / 2` (`0 < δ < t₁`, `δ < 1/8`), together with the lift, physical, readout and cover clauses on the OUTSIDE half (`t ≤ δ`, `|τ - jTau j| ≤ δ`, `jSide j (τ - jTau j) ≤ 0`; `t = 0` and the endpoint included).
  - `chart_readout T w j t τ hm hside hl ht`: `fMap … (junctionIndex T w j) ⟨junctionQ t τ, hm⟩ = truncC3Map …`, for ANY `hm : junctionQ t τ ∈ jSW T w j` on the outside half.
  - `physical T w j t τ hl ht`: for ANY `τ` whose `outsideLift j τ ∈ [1/2, 1]`, the outside-inclusion formula with the `(1 - t)` reduced normal.
  - `outside_radius`: `portRadius ≤ (jOut (jNeg T w) j q).1.re` on the closed outside half of `jSW`, ALSO off the seam.
  - Further helpers: `loop_left`, `loop_lift_any`, `lift_mem`, `parent_lift`, `outsideRect` (`_isCompact`), and the definitions `junctionIndex`, `junctionQ`, `outsideLift`.
- **Combining with Codex-2.** The full junction neighbourhood is this OUTSIDE half plus Codex-2's LOCAL half, with the same junction chart `junctionIndex T w j` and the same `Q = (τ - i t/8, 0)`.

## Receipts

All receipts: Lean 4.35, zero warnings. The olean hashes equal the committed `objects/`.

| receipt | exit | source |
|---|---|---|
| JunctionOutsideTarget-001 (frozen) | 0 | 237adba4eb2c |
| JunctionOutside-001 | 0 | fabf3a2fdd55 |
| AuditJunctionOutside-001 (ALL28, std3, safety, 15 USES, CONSUMES ×3, Codex-2 work NOT used, SUPPLIED ×2) | 0 | 814709372c5a |

## Boundary

- The OUTSIDE half only; the LOCAL half is Codex-2's. No missing supplier was found.
- Not claimed: a full C3 cover, Whitney/DET, the theorem. The original theorem remains OPEN.
