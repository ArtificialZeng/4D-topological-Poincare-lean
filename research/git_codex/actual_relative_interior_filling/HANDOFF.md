# Host handoff — writer finished after verification

Exact scope: `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/actual_relative_interior_filling/`.
Human-reported dispatch: `1286bddc9a5a9a111eacd486088cd38d104ca41a`.

Import `RelativeInteriorConsumers` using the exact `environment/environment.json` search path. Public declarations in namespace `Poincare4D.ActualRelativeInteriorFilling`:

- `actualRelativeInteriorFinal : actualRelativeInteriorFillingTarget`.
- `actualCollarImmersionFinal : actualUnconditionalCollarImmersionTarget`.
- Expanded original consumers are `actualRelativeInteriorFillingConsumer` and `actualUnconditionalCollarImmersionConsumer`; their complete literal raw types are in `RawActualRelativeInteriorConsumer.lean` and `RawUnconditionalCollarImmersionConsumer.lean`.
- The genuine local producer is `localInwardPushTarget_holds`; `compact_relative_interior` is the executed finite compact-source helper.

`F` is the original filling; it has no all-interior input assumption. The generated `F′` is interior-valued, agrees with the SAME collar on an actual open neighbourhood of the whole frontier, and has an actual fixed-collar homotopy from `F`. The final smooth immersion also starts its homotopy at original `F`, retains the whole smaller open collar and exact original edges, and has rank two at every Lens point.

The actual named `WholeCollar` has no interior-image field. This is handled by the proved `normalSlice_interior`, `collar_frontier_interior` and `exists_actual_interior_collar`; no extra raw assumption was added. `WholeCollar C` itself stays an explicit honest upstream input (C3). No genericity, framing, embedded disk, DET, geometric cancellation or original-theorem completion is claimed.

Preservation checkpoints: `CP1.json` ALL51 → `CP2.json` ALL59 → `CP3.json` ALL63. Final kernel/std3/safety receipt: `build/AuditUnconditionalCollarImmersion-001.json`, with full raw type output and declaration inventory in its `.log`. All 7 failed actual Lean attempts and their exact sources remain in `build/`; no killed attempt was retried. The predecessor manifest is unchanged (108 entries verified).

`verification.json` links every source-bound build receipt. `MANIFEST.json` is the exact host delivery list; its digest is in `MANIFEST.sha256`. Reproduce the non-mutating mathematical checks by reading the already successful receipts; `python3 environment/verify_delivery.py` revalidates artifacts and regenerates the delivery seal. The official Lean wrapper, toolchain pin and reference source/object snapshots are included. No dependency rebuild or modification of any sealed scope was performed. The author used no Git and made no commit; host integration owns the commit.
