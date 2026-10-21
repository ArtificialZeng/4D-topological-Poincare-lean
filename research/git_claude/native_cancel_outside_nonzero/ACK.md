# ACK — CL-NATIVE-CANCEL-OUTSIDE-NONZERO (packet `554bb359f2bff2422dafe1e5ee8f68f926762aa0`; spec `1aaf42f24`)

Claude ACKs `coord/dispatch/claude-native-cancel-outside-nonzero/PROMPT.md`. Its predecessor CL-NATIVE-PBALL-NONZERO is
formally handed off: proof `3d06fd3f0`, logs `3ff098caa`, handoff `75838859f`.

## Readiness check, done before any watcher baseline

The shared state `coord/orchestrator/state.json`, `external_reservations.CL-NATIVE-CANCEL-OUTSIDE-NONZERO`, reads:
- `state: READY`;
- `owner: claude`, on this worktree and branch;
- `packet_sha 554bb359f…`;
- `allowed_paths: [research/git_claude/native_cancel_outside_nonzero/]`;
- `predecessor_author_must_handoff: CL-NATIVE-PBALL-NONZERO`;
- `next_step`: "After current sole author p-ball handoff, ACK and prove…".

The read-only advisory `exact_successor_check.py` returned `BUSY`. Its blocker is the 2026-10-18 reservation
`CLAUDE-LEVEL-TUBE-DESKTOP`:
- state `SUBMITTED/AWAITING_HANDOFF`;
- paths `research/git_claude/shrinking/Tube*.lean`, `WhiteheadTube.lean`, `WhiteheadStages.lean`;
- candidate `d0fbb996`.

That reservation belongs to this SAME desktop author, and its paths are disjoint from this scope. Native lanes have been
dispatched past it since then. No second writer or CLI is started: this session continues as the sole author. Root
may reconcile that stale row.

## Scope and inputs

- **Scope.** The exclusive `research/git_claude/native_cancel_outside_nonzero/`, prepared by root in `f43f6c096`.
- **Exact target.** `source/NativeCancelOutsideTarget.lean`, sha256 `cb766fbc…`. It is byte-identical (`cmp`) to the
  packet's `ExactTarget.lean.txt`, and its precompiled object is `a0309448…`.
- **Environment change: one line.** This scope's `environment/environment.json` gains
  `research/git_claude/native_pball_nonzero/objects` right after the scope's own objects. This lets the frozen p-ball
  helpers be imported at their real SHA `3d06fd3f0`, as the packet requires, instead of being copied.
  - All 13,222 other module oleans resolve to byte-identical files in both environments.
  - Nothing is rebuilt.

## Plan (reference CancelField.lean:1961–2003)

The theorem is `CancelOutside.nativeCancelOutsideTarget_holds [T2Space P]`, proving EXACTLY
`NativeCancelOutsideTargets.nativeCancelOutsideTarget`.

- **CP1, coefficients and the ζ = 0 orbit.**
  - The literal β/ψ/β′/ψ′ identities and `βψ ≠ 0 ⇒ β′ψ′ = 1`.
  - From `PBallNonzero.pb_pi_of_zeta_zero`, `ζ = 0` on the actual oriented tube gives `π c₂ x = χ_q u₀`. This uses
    `w_eq_sheet_ζ`, `sheet_zero` and `C.cone.data.entry`, so `x = F.flow (c₂ − g x) (χ_q u₀)`.
- **CP2, buffered axis capture.**
  - **p side.** `g x < lo₂` puts `x` in the actual `p` ball `{‖y‖² < 3ε}`. This uses the `entry` orbit, the index-zero
    positive ray and DS185's `ρB² < 3ε`; my `pb_axis_of_pi` is reused where it applies.
  - **q side.** `hi₁ < g x` puts `x` in the actual `q` ball. This uses the actual arms and backward confinement only:
    the `pb_level_le_of_pi` technique, together with DS185's `uB² < 3ε`. Confinement is never applied forward.
- **CP3, outside both balls.**
  - Both pushes vanish (actual push support, then DS185).
  - In the oriented tube, `S = 0` gives `df(S) = 0`, so `βψ = 1/2`, so `β′ψ′ = 1`. Then `λ > 0` gives `Z = 0`,
    hence `ζ = 0` and a fade level, which contradicts CP2.
  - Off the oriented tube, `S = V ≠ 0` by `D.neg`.

## Boundaries

- No new premise: no axis capture, orbit, nonzero or coefficient certificate.
- Not claimed: the ambient combination with the p-ball and q-ball, the 0/1 cancellation, Whitney/DET, a product, or
  Poincaré.
- One strict std3 exact-target gate, then a proof commit and a SHA handoff. Every failed receipt is kept.
- No push, and no account, model or permission change.
