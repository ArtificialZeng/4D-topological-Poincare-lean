# CLI4 handoff: actual collar immersion bridge

New scope: `research/git_codex/actual_collar_immersion_bridge/`.
Dispatch: `0f90fb0f3c4ee27f527838a082daef9ba75f7dbe`.
Preceding insertion ALL36 is preserved. No Git/models/push/foreign writes or
dependency rebuilds; host owns any commit. No ordinary review wait.

Import `ActualCollarBridgeConsumers` using this scope's
`environment/environment.json`. Namespace:
`Poincare4D.ActualCollarImmersionBridge`.

Exports:

- `actualGlobalCollarExtensionTarget_holds` and expanded
  `actualGlobalCollarExtensionConsumer`: actual global continuous extension
  from the original lens filling, equal to the same collar on an open full
  frontier neighborhood, globally interior, constant far away and smooth on
  the protected/outer germs.
- `actualCollarImmersionBridgeTarget_holds` and expanded
  `actualCollarImmersionBridgeConsumer`: globally smooth map on actual Plane,
  rank two on the whole actual lens, exact original edge parameters and same
  open collar germ, with actual homotopy from original F fixed on a smaller
  open collar.
- `actualCollarBridgeFinal`: both frozen original-data contracts.

HONEST raw inputs remain the actual `WholeCollar` and original interior
filling condition `∀ z : Lens, JFour.IsInteriorPoint (F z)`, alongside the
actual original F/N germ data. The latter is the remaining upstream
**interior-filling obligation**; component nullhomotopy does not supply it
automatically. A global extension is constructed, not assumed.

The actual real CLE `Complex.equivRealProdCLM` handles source/derivative/rank
transport. C2 finite smoothing is used on a large compact; C2 finite immersion
is used only on the SMALL actual lens. No rank is claimed on the constant
outer boundary of the large smoothing region. The topological comparison E
is never treated as smooth. No `Boundaryless X` assumption is added.

Evidence: `CP1.json` (ALL38 genuine global extension), `CP2.json` (ALL49 final bridge
and all-owned audit), `verification.json`, all `build/` attempts,
`environment/target-freeze.json`, named API pins/snapshots under
`environment/`, `MANIFEST.json`, `MANIFEST.sha256`. Every failure is retained.
Recheck without recompilation:

```sh
cd /Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/actual_collar_immersion_bridge
python3 environment/verify_delivery.py
```

Remaining DAG: actual whole collar (C3) and interior-filling producer → this
proved relative extension/immersion bridge → actual immersed selfpair
genericity (C2) → relative framing/embedded-disjoint disks/DET → moves and
geometric cancellation → same-W product → original theorem. Global oriented
intersection/group-ring comparison and actual vanishing also remain separate.
