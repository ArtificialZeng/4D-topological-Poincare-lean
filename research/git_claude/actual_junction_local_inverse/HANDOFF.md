# HANDOFF: CL-RESUME-JUNCTION-LOCAL-INVERSE

Claude-Q, branch `agent/claude-q`, scope `research/git_claude/actual_junction_local_inverse/`. Not pushed. Commit author: `Claude proof engineer <claude@local.invalid>`.

## Commits

- ACK: `49faee1c7`.
- Freeze: `3ea4e5517`. It imports Codex-2's frozen target `957e7cdf6`, and records the phase-normalisation check.
- Proof: `a3867ede6`.

## For root and Codex-2

- **LEAN_PATH.** Prepend `research/git_claude/actual_junction_local_inverse/objects` and `research/git_claude/actual_full_local_arc_track_formula/objects` to Codex-2's COMMITTED `actual_junction_track_piece_cover` LEAN_PATH. This is exactly `environment/environment.json`.
- **Import.** `import JunctionLocalInvProof`, namespace `Poincare4D.ActualJunctionLocalInverse`.
- **Producer.** `junctionLocalInverseTarget_holds : Poincare4D.ActualJunctionTrackPieceCover.junctionLocalInverseTarget`, exactly Codex-2's frozen type (also `junctionLocalInverse_exact`). This discharges the local-half inverse leaf consumed by root's `fullC3ImageCover_of_junction`.
- **Reusable lemmas.**
  - `track_port`: the local-half track as a parent patch point, with its port-disk point on the `π/2` rays, both junctions and signs.
  - `seam_readout`: the junction chart at `(τ, 0)` is the literal time-zero value.
  - `track_zero`: the time-zero track is `localInclusion (arcPatch)`.
  - `jDiskInv_angles`: exact polar angles.
  - `cdisk_diskPoint`.
  - `arc_left`/`arc_right`: the end pieces for `δ ≤ 1/100`.
  - `twist_right`, `big_radius_bounds`.
  - `trackG`/`continuous_trackG`/`trackG_eq`: the continuous clamped track.

## Receipts

All receipts: Lean 4.35, zero warnings. The olean hashes equal the committed `objects/`.

| receipt | exit | source |
|---|---|---|
| JunctionLocalInvFreeze-001 | 0 | 87b37980c1a9 |
| JunctionLocalInvProof-001 | 0 | 67874e318026 |
| AuditJunctionLocalInv-001 (ALL28, std3, safety, 27 USES, CONSUMES ×4, target module = Codex-2's `JunctionLocalInverseTarget`, SUPPLIED ×2) | 0 | 79b180d6aec1 |

## Notes and boundary

- **Phase.** The specification's `(π/2 : ℂ)` phase normalisation was VERIFIED against the original atlas (`FREEZE.md`); no counter-computation.
- **Probes.** Two probes were TIME-killed. The cause, an implicit-argument unification in `cdisk_injective`, was located by bisection; no killed run was re-run unchanged.
- **Not done here.** The angular IFT and compact cover (Codex-2), and the whole-C3 assembly (root).
- **Not claimed.** Whitney/DET and the theorem. The original theorem remains OPEN.
