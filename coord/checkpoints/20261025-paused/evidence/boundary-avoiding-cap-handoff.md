# HANDOFF: CL-RESUME-OPPOSING-BOUNDARY-AVOIDING-CAP

**ACK_STOP_AFTER_CURRENT.** This was claude-q's last allowed task under integration `e2c65c0d7` `coord/STOP_AFTER_CURRENT.json` (`DRAINING_CURRENT_TASKS`).
- After this handoff commit claude-q STOPS: no successor, no new model, no push.
- All sources, WIP and history are kept as they are. Resuming requires an explicit human request.

Claude-Q, branch `agent/claude-q`, scope `research/git_claude/actual_opposing_boundary_avoiding_cap/`. Commit author: `Claude proof engineer <claude@local.invalid>`.

## Commits

- ACK: `44f8fe357`.
- Freeze: `75b29a928`.
- Proof: `0582887e3`.
- This handoff also adds the receipts' environment snapshot `environment/archive/277ef018….json`, which was missing from the proof commit.

## For root and Codex-4 (next consumers)

- **LEAN_PATH.** Use exactly `environment/environment.json`:
  1. `environment/overlay` (ONE symlink `NativeInteriorCharts.olean` → `codex` `actual_native_interior_pair`);
  2. this scope's `objects`;
  3. Codex-4's committed fixed-curve path, verbatim;
  4. my 12 remaining boundary-curve dirs.
- **Why the overlay.** Plain concatenation of the two lines FAILS at import in either order (duplicate `EFour` / `coreInPuncture`). The overlay route is certified constant by constant in `ENV_COMPATIBILITY.md`: 88928 constants, 0 mismatches. A consumer that adds MORE supplier lines must re-run `environment/check_env.py` (extended with its side) and must not reorder the path.
- **Import.** `import BoundaryAvoidCap`, namespace `Poincare4D.ActualOpposingBoundaryAvoidingCap`.
- **Producer.** `opposingBoundaryAvoidingCapTarget_holds T hT w g d hg hd hrank hint htrans htriple ε hε hcollar` gives `a` (`0 < a < ε`, `a < 1`) and ONE `β` with:
  - global smoothness; rank and interior on `closedBall 0 1`; `NativeSelfTransverse`; `selfTriples = ∅`;
  - `RelativeReplacement d β (ball 0 (1 - a/2))`;
  - `β = d` and avoidance of `g(K)` on `|‖z‖ - 1| < a/2`;
  - avoidance of `g(K)` on the closed band `1 - a ≤ ‖z‖ ≤ 1`;
  - `Disjoint (β '' closedBall 0 1) (g '' sphere 0 ((1 + t₁) * outerRadius (kinkCount 2 w)))`.
- **Collar lemmas.** `collar_of_outside`, `collar_of_band`, `annulus_facts`.

## Receipts

All receipts: Lean 4.35, zero warnings. The olean hashes equal the committed `objects/`.

| receipt | exit | source |
|---|---|---|
| BoundaryAvoidCapTarget-001 (frozen) | 0 | 90c55ad4c30e |
| BoundaryAvoidCap-001 | 0 | 75776663ff13 |
| AuditBoundaryAvoidCap-001 (ALL11, std3, safety, 18 USES, CONSUMES ×8, SUPPLIED ×2, ENV clause) | 0 | e50cbbc20be1 |

## Boundary

- No old finite-hit ledger is claimed to survive: Codex-4's finite open controls and a later cross preparation must re-establish it while keeping this open control.
- Not claimed: embeddedness or self-transversality of `g`, paired source geometry, Whitney/DET, the theorem. The original theorem remains OPEN.
- **Known upstream environment debt** (not fixed here, not mine): two different modules named `NativeInteriorCharts`, and a flat `ProperCoreExtension` chain alongside a namespaced one.
