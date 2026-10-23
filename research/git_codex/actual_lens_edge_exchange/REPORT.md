# Actual lens edge exchange — author verified

Task: CX-ACTUAL-LENS-EDGE-EXCHANGE, integration contract `76ffdb2e72858ec502e60f6ced85dec7492a66ed`.

## Exact result

Using the existing `Poincare4D.WholeWhitneyCollar` definitions, the literal polynomial map
` sigma (x,y) = (x, x*(1-x)-y) ` is a global smooth involutive diffeomorphism of the actual source plane. For every real parameter `t`, it exchanges `diam t` and `upper t`, preserving `t`, and fixes both corners. It preserves the lens, its interior and its frontier by both image and preimage. Consequently precomposing any map by sigma preserves the three corresponding image sets.

The original `WholeCollar` consumer is proved with its unchanged ambient and geometric quantifiers: `C.map ∘ sigma` is smooth on the open set `sigma ⁻¹' C.neighborhood`, that set contains the full original frontier, and the two original arc formulas are exchanged pointwise for every `t ∈ [0,1]`. All three image equalities also hold for the original `C.map`.

## APIs

Objects: `research/git_codex/actual_lens_edge_exchange/objects` in codex-desk.

Import `LensExchangeCore`, namespace `Poincare4D.ActualLensEdgeExchange`:

- `sigma`, `contDiff_sigma`, `sigma_involutive`, `edgeExchangeDiffeomorph`.
- `sigma_diam`, `sigma_upper` (simp lemmas for all real parameters).
- `sigma_corner_zero`, `sigma_corner_one`.
- `sigma_image_lens`, `sigma_image_interior`, `sigma_image_frontier`.
- `sigma_preimage_lens`, `sigma_preimage_interior`, `sigma_preimage_frontier`.
- `composition_images`.
- `lensEdgeExchangeTarget_holds`.

Import `LensExchangeConsumer`: `actualWholeCollarEdgeExchangeTarget_holds`.

Import `LensExchangeRaw`: fully expanded `actual_lens_edge_exchange` and `actual_whole_collar_edge_exchange`.

## Actual source and reuse check

The definitions are imported from codex-3 `research/git_codex/whole_whitney_collar/source/WholeCollarTarget.lean`; the original `lens`, `diam`, `upper`, `WholeCollar.map`, `WholeCollar.left` and `WholeCollar.right` are used directly. No replacement source geometry is introduced. Searches across codex-desk/codex/codex-2/codex-3 `research/git_codex` for lens exchange/reflection names and the polynomial formula found no existing matching result. The existing `CornerSourceCoordinates.sourceHorizontalFlip = (1-x,y)` changes corners and is a different map.

## Verification

Target001 was compiled and frozen before Core. Target001, Core001, Consumer001, Raw001 and Audit001 all exit 0, with no warnings, using the bounded official Lean 4.35.0 environment. The raw consumer types are checked definitionally equal to the two frozen targets. The full owned-module audit includes 27 declarations (0 private, 5 generated) and admits only `propext`, `Classical.choice`, `Quot.sound`; it rejects owned axiom, unsafe, partial and implementedBy declarations. Receipt source, snapshot, environment, log and object hashes were checked against the actual bytes. See `VERIFICATION.json` and `build/*-001.json`.

## Boundary of this result

This theorem exchanges the polynomial lens edges at the same parameter. It does not identify a half-circle clock with those parameters; root is separately proving the explicit rational half-disk-to-lens map. It does not construct a new `WholeCollar` corner-germ package, transport prescribed framings, construct Whitney moves, or prove `BoundaryData`, Casson standardness, DET or the final theorem. Combining sigma with root's genuine partial diffeomorphism is the next consumer. This is an author-verified candidate, not a claim of independent semantic acceptance.
