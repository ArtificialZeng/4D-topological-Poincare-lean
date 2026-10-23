# ACK — CL-ACTUAL-CORRECTED-FINITE-ATLAS

- Contract: `/Users/zeng/Lean4D-worktrees/integration/coord/lead/tasks/CL-ACTUAL-CORRECTED-FINITE-ATLAS/TASK.md`,
  integration `0db6e4bc9`, as relayed by the user.
- Start condition met: the previous task CL-ACTUAL-RELATIVE-CANCELLATION-ASSEMBLY is sealed (proof `afb918990`,
  handoff `bd364c4d1`; Codex limited review `91f47a1b8` PASS_WITH_SCOPE).
- Owner: Claude-Q, same author and session. Worktree `/Users/zeng/Lean4D-worktrees/claude-q`, branch `agent/claude-q`.
- NEW exclusive scope: `research/git_claude/actual_corrected_finite_atlas/`. No Codex scope or canonical/synced file is
  edited; suppliers are imported read-only as pinned compiled objects.
- Dependency: root `CorrectedBoundaryMain` (proof `ec859a7d3`, handoff `7770971ad`): the literal `retainedBoundary`, its
  closedness, its full quotient preimage, and the exact rim iff. These are not reproved.

Target (to freeze FIRST, full raw):
```
∀ n sign count childSign (x : CorrectedNext sign count childSign),
  ∃ e : OpenPartialHomeomorph (CorrectedNext sign count childSign) (EuclideanHalfSpace 4),
    x ∈ e.source ∧ HalfSpaceBoundaryRestriction.Compatible e (retainedBoundary sign count childSign)
```
It covers EVERY quotient point, including the real rim, `n = 0` and zero-kink children. No supplied atlas, model
homeomorphism, collar certificate or boundary-correctness hypothesis.

Then, in this same scope: the chosen `ChartedSpace`, `IsManifold (𝓡∂ 4) 0`, and manifold boundary = the SAME
`retainedBoundary`.

Route:
- transport the canonical finite atlas through actual common open adjunction coordinates, with the corrected child
  twist absorbed by an explicit window reparametrization;
- use the explicit parent tubes' enlarged parent window (root's `wideBoundaryChart` / parent collar `68ce13097`);
- use off-trace charts from the original blocks.
If a genuinely missing producer appears, I will report its exact statement rather than assume it.

Not claimed: piecewise-smooth mapping cylinder, annular shadows, prescribed Kirby zero-framing, full Stage, 4.3/4.4,
DET, the product. No push, no new agents or models.
