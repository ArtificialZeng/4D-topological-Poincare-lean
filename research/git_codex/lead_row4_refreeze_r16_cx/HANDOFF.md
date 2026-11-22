# LEAD-R16-CX-ROW4-REFREEZE handoff

The D1/D2 revision is in `Poincare4D.Row4Revision2`. Its statements are in `source/R4XStatements.lean`. `CHANGES.md` maps the original contracts to the repaired ones. `LEAVES_AFTER.md` lists the exact residual leaves, and `REVIEW_NOTE.md` gives the independent review checks.

Theorem 4.2 strong, Theorem 4.4 strong and the six-component Row 4 conclusion use the original frozen declarations. The assembly retains the original proof bodies after rebinding the four leaves that mention the repaired types.

The actual Theorem 4.2 placement proves D2 with equality to the union of the certified compressed child images. The upper image is disjoint from the physical boundary. The inputs are `h41 : theorem41Strong`, the host `G : GeometricTower Q 3`, and `pin : BlockPin G`. The original `P` and `J` are selected by the accepted branch and child providers, and the collar family is `certifiedCollars Q`.

The outstanding field for the full `Graft` on this exact placement is `Graft.whole.smooth`, named `actualPlacementSmooth h41 G pin` in the scope. Its type is
```lean
(B7Theorem42Actual.actualPlacement h41 G pin).I.IsSmooth G.smoothStage
  (B7GraftSource.theorem42Tower h41 G pin).smoothStage
```
This asks for smoothness and full derivative rank in the two supplied rounded atlases, in addition to the already-proved embedding. `actualGraft` uses this single extra hypothesis and `actualGraft_agrees` retains agreement through level 2. The general smooth `graftTarget` remains open.

## Official verification

- `R4XStatements`, `R4XAssembly`, `R4XInhabit`, and `R4XAudit` each exited 0 on their first official Lean 4.35.0 build. The four receipts are in `build/` with suffix `-001.json`. Their source, probe, snapshot, object, log and environment hashes were checked.
- The throwing audit checked 104 owned declarations and 88,304 transitive constants. It found exactly `propext`, `Classical.choice`, and `Quot.sound`.
- From `source/`, run `shasum -a 256 -c ../STATEMENT_FREEZE.sha256` to check the revision freeze.
- T1, T2, and T4 are complete. T3 supplies the full D1 leaf and the exact topological D2 clause. Full smooth inhabitance on the exact actual placement is reduced to the named field above.
