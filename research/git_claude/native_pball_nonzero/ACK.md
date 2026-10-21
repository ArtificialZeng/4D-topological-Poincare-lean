# ACK — CL-NATIVE-PBALL-NONZERO (root dispatch `27acf6192655939a079b8d7f24de08bf0b8d48a5`; spec `3049fb2f6`)

Claude ACKs `coord/dispatch/claude-native-pball-nonzero/PROMPT.md`. The watcher event and the user's message are this
SAME task: one author only.

Work stays in the same session and worktree, in the new exclusive scope `research/git_claude/native_pball_nonzero/`,
using root's prepared official 4.35.0 `environment/build.py` (byte-identical to earlier lanes) and the 642-entry
`LEAN_PATH`. `source/NativePBallNonzeroTarget.lean` is byte-identical (`cmp`) to the packet's `ExactTarget.lean.txt`,
sha256 `afab6506…`. It binds `[_instT2 : T2Space P]` explicitly.

## Plan

**Theorem.** `nativePBallNonzeroTarget_holds` in `NativePBallNonzero.lean`: the literal `pChartCancellationModel C k y ≠ 0`
on the WHOLE `p`-ball `‖y‖² < 3ε`. It follows reference `CancelField.lean:1603–1787`, using the plateau definitions at
`974–996` and the formulas at `1073–1124`. Each checkpoint continues straight on to the next.

- **CP1: actual axis identification.** If `ζ = 0` inside the actual oriented tube, the `p`-coordinate lies on the axis
  `C.e₁`, at the right level and radius. This is derived from:
  - the same `C.data.entry`, the actual selected `q` arm, and my actual `w_eq_sheet_ζ` and `flowedSheet_ζ`;
  - the actual index-zero flow rays, and `C.e₁_eq`.
  It is not a premise.
- **CP2: the oriented tube, `ζ ≠ 0`.** This consumes `k.hdB` and my actual `pChartZ` orthogonality and scaling, which
  give a positive defect sign and nonzero `Z`.
- **CP3: outside the oriented tube.** The canonical model's nonzero and annular bounds (`NativeCancelModel`), plus the
  actual axis/tube inclusion from `k.hcone`, give the annulus contradiction.
- `λ > 0` is derived from `ν − η > 0`; it is not an input.

## Boundaries

- I do not redo the hdB, the full constants, the transverse field, the canonical `C` producer, or the reference
  model's pure inequalities.
- No ambient `S` is claimed; the q-ball (DS187), the global `S` (Codex) and the cancellation itself are not done here.
- One owned/std3/safety/exact-target gate, then a proof commit and a SHA handoff.
- Every failed receipt is kept. No push, and no account, model or permission change.
