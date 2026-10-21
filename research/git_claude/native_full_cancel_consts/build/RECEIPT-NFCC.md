# RECEIPT — CL-NATIVE-FULL-CANCEL-CONSTS (root dispatch `cfa8fceba4763edc756337f589a5c561fc0c84a6`; spec `0bce83784`)

Author: Claude, worktree `/Users/zeng/Lean4D-worktrees/claude`, branch `agent/claude`. Exclusive scope
`research/git_claude/native_full_cancel_consts/`; ACK `c6def120a`.

## Read-only sources

- **Reference.** `stable435/.../Cancellation/Setup/CancelField.lean:1073–1089` (`CancelConsts`) and `2726–2759`
  (`exists_cancelConsts`). These are ported, NOT imported.
- **My actual hdB**, called and not reproved: `CancelHdB.native_cancel_hdB`, proof commit `2c67983b`.
  - source sha256 `d63cf78643a22f27208118f22eb15ac1239287faef82e79854a79e2921dddba2`;
  - olean sha256 `16efa7bcf2a87a61c2a75b9b4362fbce105ccdff48e431cc29a4b69fddd70f01`.
- **Root's actual normalized cone**, called and not reproved: `CancelNormalizedCone.exists_nativeCancelConeConsts`. No
  proof commit was supplied; it is pinned by hash.
  - source sha256 `69d48e53e9f0293047796a056c5bdabfb427370140f5a2e661d3dceae8a2cac9`;
  - olean sha256 `9b5cac6d4075099fab6a50a30c38e8ad09326f799ee0777dc08d6b483752210f`.
  - `NativeCancelAxisTube.lean` `85757092…` and `NativeCancelOrientedAxisCone.lean` `8b4a7de1…`.

  All six hashes match Codex's `native_full_cancel_consts_spec/SOURCE_MANIFEST.json`, checked at ACK time.
- **Exact target.** `source/NativeFullCancelConstsTarget.lean`, sha256
  `337d200dd8f73df7c235add40020f78ca512b5ae0fafb4884571aee5c33ba499`. It is byte-identical (`cmp`) to the packet's
  `ExactTarget.lean.txt` at integration `cfa8fceba`. Root's build `-001` is exit 0. It binds `[_instT2 : T2Space P]`
  explicitly.

## Runtime

- Official Lean 4.35.0.
- Root's prepared `environment/build.py` (sha256 `e39968d5ae51d73a5c1db0c202c3399c3455b7f7c2de4f48cf647db4c0ec9190`).
- `environment/environment.json` (sha256 `441c718abd2fef694f08bff6a94cc6f8b5bdb4c41ac71d86cd0d710850e7bec6`), with 633
  `LEAN_PATH` entries.
- Self-watchdog: build 9 s, gate 11 s, peak RSS < 4.1 GB.

## Source

| file | sha256 | final build |
|---|---|---|
| `source/NativeFullCancelConsts.lean` | `e7b00b6d79ec264442ebbfd45590bce67d69b6b57d8b8efede78a19af37720a1` | `build/NativeFullCancelConsts-001`: exit 0, no messages (first build) |
| `source/GateNFCC.lean` | `24cc27ea156138c9d3c811a4a4c6ee8e709791a5c0e5e2baf51a4d8fb2c56e6a` | `build/GateNFCC-001`: exit 0 (first run) |

The olean, not committed, is `NativeFullCancelConsts.olean`, sha256
`dd921b5bf9d76c77f89ee4bcf2ef506c4b729402f98263b71436ebcd8fb42a46`.

## Attempt history

There are no failed attempts: the source compiled clean on its first build, and the gate passed on its first run.

## Gate (`build/GateNFCC-001.log`)

- The gate is strict and ALL-owned, including private and generated declarations. It throws on:
  - a non-std3 axiom;
  - an owned axiom;
  - an `unsafe`, `partial` or `implementedBy` declaration.
- Result: `MODULE NativeFullCancelConsts 2`, `MODULE NativeFullCancelConstsTarget 32` (spec, safety only), `COUNT 34`,
  `STD3 #[propext, Classical.choice, Quot.sound]`.
- `#print axioms nativeFullCancelConstsTarget_holds` gives `[propext, Classical.choice, Quot.sound]`.
- An independent `example` re-proves the target for arbitrary `P`/`U`/`g`/`a`/`b`, with the target's explicit
  `T2Space` binder.
- The source contains no `sorry`, `admit` or `axiom`.
