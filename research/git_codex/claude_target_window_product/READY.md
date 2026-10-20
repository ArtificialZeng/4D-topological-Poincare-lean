# Approved target-window realization and endpoint checkpoint — author ready

Task: `CX-CLAUDE-TARGET-WINDOW-PRODUCT`. This is the checkpoint approved in integration's `ROOT-APPROVAL.md`; it does **not** close the parent product problem.

All declarations below are in `Poincare4D.ActualBoundaryPsi.TargetWindowProduct`.

## Actual mathematical output

1. `actualWindowHomeo (s : Bool) : targetWindowCoord s ≃ₜ targetWindowActual s` is constructed. It realizes the exact coordinate set in the original `BoundarySphere 1`, with the specified base and normal readouts (`actualWindowHomeo_base`, `actualWindowHomeo_normal`). The proof first constructs the full short-cylinder homeomorphism by compactness and angle injectivity, then restricts it using an exact exterior-predicate equivalence.
2. `targetInterior_gauge` proves equality of the deleted strict transverse interior for **every** original longitude/normal gauge pair. In particular `targetWindowActual_gauge` identifies the fixed `true,false` coordinate choice with the original corrected target for any later chosen gauge. No marked-target condition was replaced.
3. `floorSurf_subset_targetWindowCoord` proves inclusion of the **whole** existing floor surface, including its lateral tube-A band. `ceilingSurf_subset_targetWindowCoord` proves inclusion of its entire `windowR` image, including tube B. Flat-page exclusion uses original `target_level_classify` and the exact hole-radius formulas; band exclusion uses actual `injective_target` and the explicit original parameter `tubeBoundaryParam`. The ceiling-band proof uses Claude's actual `tubeChart_sym`.
4. `bandLev_mem_windowInterval` proves the genuine piecewise band lies within `[2π-1/4,2π+1/4]`. This was independently implemented by the scoped helper from the original affine/hook formulas and constants.
5. `floorSurf_outer_compatibility` proves the exact outer marking with `rhoSurf = qrotTor (xor s true)`; its result is `(2π+1/4,q)`. `actualWindowHomeo_outer` identifies the whole retained outer cylinder with the original `parentOuter (outerParam θ hq)`.
6. `targetWindowCoord_nonempty` supplies a concrete nonvacuity witness. The actual window retains every point of the original outer cylinder.

The fully marked product statement is now typed as `FullProductExists`. There is no theorem or supplied hypothesis asserting it.

## Validation

Official Lean 4.35.0, inherited frozen Claude objects read-only. All four mathematical modules compile with empty final logs:

- `ActualTargetWindowRealization-006.json`
- `ActualTargetWindowBandBounds-002.json`
- `ActualTargetWindowMarkings-003.json`
- `ActualTargetWindowEndpoints-007.json`

Final combined `Audit-003.json` audits **ALL113 owned declarations**, including generated/internal declarations: only `propext`, `Classical.choice`, `Quot.sound`; no owned axiom, unsafe declaration, partial declaration, or `implementedBy`. The terminal homeomorphism and all endpoint/outer theorems also have explicit transitive axiom prints.

`COMPILATION_BINDINGS.json` records the successful receipts and source hashes. `SOURCE_BINDINGS.json` records the six direct/terminal inherited source/object bindings; no unchanged library was rebuilt. `host-files.txt` is the precise new-scope commit manifest. Root owns Git and the shared task registry; no commit SHA is invented here.

Rebuild each named module with `python3 environment/build.py MODULE` from this directory, then rebuild `Audit`. The environment resolves the existing official toolchain and frozen receipt object paths.

## Residual obligation and next checkpoint

`FullProductExists` remains OPEN. No four-cell decomposition, compatible eight-face maps, marked ball fillings, window gluing, E2, boundary psi, Casson/DET/HC, or original Poincare theorem is proved here.

The next genuine geometry checkpoint should specify **one actual quadrant cell as a literal subset of this targetWindowCoord**, its six prescribed faces and intersections, and its marked sphere/ball homeomorphism before dispatch. No cell contract or desired cell certificate has been added as an assumption.

Claude source-chart and source-isotopy work was not read beyond direct frozen dependencies or modified. Credit for the floor chart/rotation/symmetry stays with receipts 65–67; the new proofs consume them explicitly.
