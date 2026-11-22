# R16 A9 continuation 2 — non-vacuity

## Frozen binders and actual production

| Frozen proposition | Exact inputs and output | Actual status on the pinned case |
|---|---|---|
| `Row4Design.a9Target` | `∀ (Q : LevelTree) (G : GeometricTower Q 2), BlockPin G → ∃ (R : Row3Output (SpinesR3Assembly.finiteSpines Q 2)) (E : Row3Geometry Q), RootChartsCompatible G.smoothStage E.charts ∧ (∀ a, Nonempty (NormalCrossings (E.core_immersion a))) ∧ Nonempty (Row3WhitneyDual R E)` | A9 binds `E` existentially. Its conclusion is impossible for an actual pinned G. The linear tower has `linearTree_lowNonterminal`. `ParentCollarLead.smoothStageTarget_holds_nov18` supplies `SmoothStage linearTree 2`. `PlacementContractR3.correctedCalibration` and `SpinesR3Assembly.finiteSpines` fill the two other fields. The block pin is definitional. |
| `R2.torusCompressionBridgeTarget` | `∀ (T : LevelTree) (R : Row3Output (SpinesR3Assembly.finiteSpines T 2)) (E : Row3Geometry T), Nonempty (Row3AlgebraicDualOutput R E)` | `R2.r2_row3OutputTarget_holds` supplies the actual R under `LowNonterminal T 2`. `E` is EMPTY by `B4X.row3Geometry_isEmpty_of_lowNonterminal`. Hence this bridge is vacuous on the pinned slice. Its universal statement has no low-nonterminal premise. |
| `R2.torusTransverseOnceTarget` | `∀ T : LevelTree, Nonempty (Row3Geometry T)` | False on `linearTree`. Its input T is inhabited and its output is EMPTY by the same theorem. |

`A9X.linearPinnedTower` and `linearPinnedTower_pin` in `cont2/source/A9XObstruction.lean` supply the concrete test input. `Row4Design.lowNonterminal G` applies to every depth-two G. `R2.r2_row3OutputTarget_holds` supplies the literal R, and `A9X.depthOnePort_nonempty` proves there is at least one actual port. The contradiction is a resident point of the literal torus required by `E.torus_eq`. The field `E.torus_regular` forces an open four-dimensional Euclidean chart there. B4X proves the point has no such chart in the containing handle. This strengthens the complement-only obstruction diagnosed in run 1.

`lemma31MovesTarget`, `geometricDualNegligibleTarget` and `lemma31Target` bind E universally under `LowNonterminal Q 2`. `towerNeighbourhoodTarget` binds it universally after receiving the pinned G. All these consumer slices are vacuous. A9 itself is false because it requires E as an output for the concrete inhabited pin. The run-1 conditional A9 assembler is mathematically valid and its geometry premise is false.

## Disposition of the ordered run-1 targets

1. `roundedAtlasTarget` binds E universally. Its pinned slice is vacuous. A field of `RoundedAtlas R E` called `regular` does not repair `E.torus_regular`. Even the marked repaired sphere retains the full literal torus side. Any full-regular Euclidean immersion of that sphere in the same containing handle would require a chart at the prohibited point.
2. `nativeCoreTorusTarget` asserts existence of data composing to E. It is false by `torusTransverseOnceTarget_of_native` and the linear counterexample.
3. `compatibleNativeCoreTorusTarget` also asserts existence of E, for the concrete pinned input. It is false by `compatibleGeometry_of_native`.
4. `nativeFamilyCoefficientTarget` and `familyPreparationTarget` bind E universally. Their pinned slices are vacuous. The accepted one-move assembler does not produce a boundary-compatible problem or supply geometric coefficients in a repaired ambient.

## Repaired Row 3 compression contract for T2

The proposed exact target is `A9X.pinnedOneSidedCompressionTarget` in `cont2/source/A9XRepairContract.lean`.

```lean
def pinnedOneSidedCompressionTarget : Prop :=
  ∀ (Q : LevelTree) (G : GeometricTower Q 2), BlockPin G →
    ∃ R : Row3Output (SpinesR3Assembly.finiteSpines Q 2),
      ∀ a : PortIndex Q 1, Nonempty (MarkedOneSidedCompression G.smoothStage R a)
```

The witness retains the exact terminal map in the original `Complement Q`, a relative homotopy from the literal source compression fixing the torus side, and a relative homotopy from `baseRounded` fixing the fold exterior and the old cutoff circle. At each signed rim the witness gives the actual inward-strip coordinate read and smooth real rank two across a neighbourhood that includes the former band interfaces. The cap collar carries the actual strict-arm chart read and verified rank, with a transfer to the prescribed smooth stage. The inward strip is embedded in the original complement and its coordinate read can be interpreted in that relative topology. Its model need not be the domain of an open Euclidean chart at a retained rim.

This is a repair of the compression component. A replacement for the full Row 4 A9 leaf still needs boundary-compatible extended-core geometry, algebraic intersection, and a new consumer specification for the same actual carriers. The cap–interior join and the regularity of the cap interior are also separate obligations. Neither a restriction to terminal trees nor deleting the torus marks is part of the repair. The concrete pinned linear tower and its nonempty port supply the required non-vacuity check.

## Compiled results

`A9XObstruction-001.json` verifies the pinned input and refutations. `A9XRootRim-001.json` generalizes the frozen bridge obstruction to any actual R and E, forcing `IsEmpty (PortIndex Q 1)`. It also shows that preserving the entire literal side rules out the old full-regular Euclidean sphere atlas even without assuming E.

`A9XRepair-001.json` supplies the replacement compression contract. `A9XNonvacuous-001.json` applies it to the same pinned linear input at an actual port. The relative-strip read spans the old band edges, and the smooth-stage result covers the entire strict cap collar. The constructions and proof terms use no frozen Row 3 geometry input.
