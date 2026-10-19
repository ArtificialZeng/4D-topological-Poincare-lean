# Actual regular-chart family refinement — CP1 / CP2

This directory closes the fidelity gap between a smaller globally-regular
Morse chart and the actual finite JointFamily. It does not identify the new
handle image with the original handle image.

## Proven checkpoints

- `ClosedHandleRefinement`: the EXISTING modelHandle region is monotone in
  BOTH positive height and radius. This proves actual ambient closed-handle
  range inclusion for `shrink`, `gapChart`, and every selected
  `RegularSphereChart`.
- `ActualJointFamilyRefinement`: `selectedSphereChart D F p` is internally
  chosen using the original Morse data. `refinedInteriorFamily` and
  `refinedJointFamily` genuinely rebuild all original fields. Same critical
  indices/centers/chart maps and same bottom/top/opposite. True smaller
  closed handles remain embedded/in-band/in-native-interior, have the full
  lower-face equation, retain pairwise separation, and avoid all original end
  boxes. Both actual sphere values are globally regular for original g/f0/f1.

All disjointness is inherited through PROVED range inclusion, not through a
new disjointness hypothesis. No false assertion of old/new handle equality.
No claim about mutual expanded-tube separation, level fundamental groups,
algebraic/geometric duality, Whitney moves, cancellation, products, or the
original Poincare theorem.

## Validation

Official Lean 4.35.0, mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679.
Both mathematical sources actually compile with exit 0 and zero warnings.
`Audit.lean` checks ALL 28 owned declarations, including private/generated,
against propext/Classical.choice/Quot.sound; owned axioms, unsafe, partial,
and implementedBy are rejected. Actual successful receipts and source hashes
are in `build/`. No objects are committed.

Root dependency: proof e3a0c07ad37a372d151c6ca2bdb2c7525d2688ca,
handoff d14b9ca06bc155498deab7262dfb911e129ddd27.

CP3 will reconstruct a NEW actual MorseInputs literal attachment source
using these new actual families, while preserving g/levels/buffers and end
families. It will NOT assert equality with the old realization source.
