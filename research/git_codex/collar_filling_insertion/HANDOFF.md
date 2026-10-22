# CLI4 handoff: collar filling insertion

New scope: `research/git_codex/collar_filling_insertion/`.
Dispatch: `e3a4db83ff5a6d4523c0f5ff1a474e1799c259fe`.
No Git/models/push/foreign writes. Previous ALL63 scope is sealed and
preserved. Host owns any commit; no ordinary review wait is required.

Import `CollarFillingInsertionConsumers` using this scope's
`environment/environment.json`. Namespace:
`Poincare4D.CollarFillingInsertion`.

Exports:

- `genericDiskInsertionTarget_holds` and expanded
  `actualGenericDiskInsertionConsumer`: actual radial reparametrization and
  closed-piece pasting for an arbitrary topological target; preserves the old
  boundary and equals the given collar on a whole outer annulus.
- `wholeCollarInsertionTarget_holds` and expanded
  `actualWholeCollarInsertionConsumer`: original actual C3 `TubeArcData`,
  supplied `WholeCollar`, and original all-circle continuous filling produce
  the requested `E`, exact whole-edge lens filling, and actual open `Plane`
  neighborhood of the complete frontier on which it equals `C.map`.
- `collarFillingInsertionFinal`: both frozen contracts together.

The supplied whole collar is an HONEST upstream input. No extra nullity,
extension certificate, target linear structure, or ambient `Boundaryless`
assumption is present. Original `circleTime`/branch/corner parameters are
retained. No smoothness of `E` or interior immersion of the new filling is
claimed.

C3's three named APIs are pinned as actually compiled live author candidates,
not claimed merged. Source/object/receipt snapshots and hashes are in
`environment/reference-inputs.json` and `environment/upstream-snapshot/`.
The C3 writer's scope was not altered or rebuilt.

Receipts: `CP1.json` (ALL26 generic insertion), `CP2.json` (ALL36 final original
consumer and all-owned audit), `verification.json`, all `build/` attempts,
`environment/target-freeze*.json`, `MANIFEST.json`, `MANIFEST.sha256`.
All failures are retained. Recheck evidence without recompiling:

```sh
cd /Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/collar_filling_insertion
python3 environment/verify_delivery.py
```

For a deliberate new compile, use `python3 environment/build.py MODULE` in
dependency order. Refresh affected checkpoints and verification afterward.

Remaining DAG: actual C3 whole-collar producer → C2 relative immersion
smoothing/gluing using this exact open germ → relative framing and
embedded/disjoint Whitney disk geometry/DET → moves/geometric cancellation
→ same-W product → original theorem. Original global orientation and actual
group-ring comparison/vanishing also remain upstream substantive inputs.
