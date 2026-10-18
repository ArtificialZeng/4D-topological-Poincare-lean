# Based generators of the two actual tube centres

This consumer connects the frozen actual tube-centre comparison to the frozen actual fundamental-group computation. It defines a concrete based loop for each actual tube centre and proves

```lean
freeGroup_generator_tubeLoop (sign : Bool → Bool) (k : Bool) :
  freeGroupEquivActual sign (FreeGroup.of k) =
    FundamentalGroup.fromPath ⟦tubeBasedLoop sign k⟧
```

`tubeLoop_freeGroup_coordinate` states the reverse-coordinate formula. These final statements have only the actual two plumbing signs and the selected kink as parameters. No homotopy, based comparison, group presentation, or generator equality is an additional hypothesis.

## Actual paths and the moving basepoint

`canonicalConnector` is the previous explicit real bridge, mapped into the whole actual space by the constructed homotopy-equivalence inverse. Its endpoint casts use the proved exact canonical-circle factorization. `canonicalBasedLoop_eq_actualBasedLoop` verifies that the resulting connector–canonical-circle–reverse-connector loop is the earlier actual free generator, as an equality of paths.

`centerComparison` extracts a homotopy from the already proved positive free-homotopy theorem for the actual tube centre. It does not assert that this homotopy fixes zero on the circle. Its actual basepoint trajectory is explicitly

```lean
centerTrack sign k := (centerComparison sign k).evalAt 0
```

This is a path **from** the actual tube-centre basepoint **to** the canonical core-circle basepoint. The specified new bridge is

```lean
tubeConnector sign k :=
  (canonicalConnector sign k).trans (centerTrack sign k).symm
```

The actual tube circle loop is the map of the unit-speed standard circle loop under `TwoKinkGeneratorTubes.coreCircle sign k`. `tubeBasedLoop` is its conjugation by precisely this new bridge.

## Based equality proof

`comparison_square` applies Mathlib's proved `Path.Homotopic.map_trans_evalAt` to the actual comparison homotopy and actual standard circle loop. It compares the tube loop followed by the basepoint trajectory with the trajectory followed by the canonical loop. This is the genuine moving-basepoint comparison square.

`tubeBasedLoop_class_eq` then uses the path-homotopy quotient's associativity and inverse cancellation. The inserted reverse trajectory cancels the actual trajectory; the resulting class is exactly the canonical based-loop class. Combining this equality with the previous exact path identification and actual free-group generator formula gives both terminal theorems. Free homotopy has not been substituted for fixed-basepoint homotopy, and the conclusion is not claimed for arbitrary unrelated bridge choices.

## Frozen dependencies and verification status

At the time this source was written, the following two research branches had passed their complete author checks but their independent reviews were still being completed:

* `research/two_kink_fundamental_group/`: seven sources, 118 declarations; exact freeze in its `source-freeze.json`.
* `research/two_kink_tube_generators/`: four sources, 37 declarations; terminal SHA256 `078f644624e0ccaa43b764709a7d4d91428a74414d163e739a2fc4ce98aba2ac`.

The parent subsequently reported independent checks passed before their canonical integration. This consumer keeps the original frozen research imports, without simultaneously importing canonical copies of those same new modules. Its author checker independently resolves the actual source closure, compares both frozen dependency snapshots, compiles the whole consumer to a fresh object, and queries every one of its 16 public declarations with official Lean 4.35.0. See `source-freeze.json`, `verify.py`, and `evidence/verification.json`. This consumer's own independent peer review is separate from its author gate.

No frozen source, reference file, or canonical aggregate was modified. The result proves the two specified actual tube-centre loops form the displayed based free generators. It does not compare a tube's product coordinates with required zero framings, prove a boundary-framing theorem, or establish Casson-handle standardness.
