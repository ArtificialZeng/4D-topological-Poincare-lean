# Exact actual block-family target

`source/BlockPositivePhysicalTarget.lean` defines

`positiveBlockFamilyTarget := ∀ (n : ℕ) (sign : Fin n → Bool), ActualLocalFamilyNativeOrientation.PositivePhysicalChanges (ThreeStageSmoothAtlas.blockMap sign)`.

The source family is exactly CP3 `blockSrc : Option (FiniteKinkPorts.Label n) → Set Ambient`, inferred from the original `blockMap sign`. The target introduces no alternate atlas and no successful determinant/orientation premise. It includes `n=0`.

The official `BlockPositivePhysicalTarget-001` receipt passed before any local producer body was authored, with zero warnings and only `propext`, `Classical.choice`, `Quot.sound`. It uses the inherited root435 environment and wrapper, with only the unique own object directory prefixed, and the unchanged 240-second/8-GiB/8-million-heartbeat limits.

The producer name fixed before proof work is `Poincare4D.ActualBlockPositivePhysicalChanges.actualBlockPositivePhysicalChangesTarget_holds : positiveBlockFamilyTarget`. The consumer is the actual root `localFamilyOrientationTarget`, followed by the actual original incoming family; those consumers are not proved by this leaf.
