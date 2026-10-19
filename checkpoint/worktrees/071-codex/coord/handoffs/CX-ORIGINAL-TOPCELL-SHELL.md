# CX-ORIGINAL-TOPCELL-SHELL

Parent task: `CX-ORIGINAL-PUNCTURED-TOPCELL-COMPARISON`.
Completed subterminal: the original top-cell supported shell geometry.
Author: Codex. Status: `AUTHOR_VERIFIED`.

Proof commit: `d42777613ee9b6b34e33a6d51ac399f525fd1c62`.
Scope: `research/git_codex/original_punctured_topcell_comparison/`.

## Exact result

`import ActualTopcellShell`, namespace `LashofOriginalPuncturedTopcell`:

```lean
theorem topCellShellContract :
  LashofTopCellShellContract.TopCellShellContract E
```

This discharges the original previously-unproved proposition in
`research/git_codex/top_cell_shell_contract/Contract.lean`. That original
source and compiled contract were not modified. The original declaration is
imported, not replaced with a different contract.

The stronger terminal `exists_actual_topcell_shell` uses the original finite
combinatorial four-manifold, original maximal nonboundary face, its entire
actual `lowerTrace`, arbitrary open trace neighborhood `V`, and prescribed
`0 < ρ < 1/2`. It produces one actual `c` and `H` with:

1. `c.source = univ` and exact original unit-ball/core and unit-sphere/trace images;
2. the same-chart doubled carrier of radius `2*ρ` inside the original cell's interior;
3. exact setwise preservation of the original cell by `H`;
4. `H '' (cell \ c '' ball 0 ρ) ⊆ V`, including the inner radius-ρ boundary;
5. identity outside the original cell's interior;
6. identity on a produced open neighborhood of the whole original outer trace.

Consequently the original weaker shell with a closed hole also satisfies the
frozen contract. There is no desired `H`, compression, ambient chart, sphere
differential equivalence, or whole-four-ball comparison assumption.

## Construction

The original all-index chart at `k = 4` supplies the actual top cell and trace.
Only its zero-dimensional free factor is removed. An inner sphere collar is
obtained by compactness. The inverse of the already-proved supported radial
compression gives the outward shell move. The existing compact-support open
embedding extension produces the actual ambient `H`. Its support lies inside
a strictly smaller same-chart ball, giving both required fixedness properties.

Source correspondence: Lashof Aarhus 1970, printed pp. 305–306, steps 3–4,
where the small open center discs of the top handles are omitted. Printed
pp. 307–309 contain the later paths/tubes and ambient push-off. This packet
does not repeat those existing geometric producers.

## Verification and module identity

Official Lean 4.35.0 compiled all three mathematical modules and the audit,
exit 0, zero warnings. The 11 public declarations have only `propext`,
`Classical.choice`, and `Quot.sound`. `Audit.lean` also prints the original
contract as the exact terminal type. `verification.json` records final
source hashes, commands, loaders, receipt paths and successful logs.

The original `Contract.olean` imports canonical `...EdwardsKirby.ActualOpenChart`
while the current producer bank uses the short module. The scope contains a
single officially compiled compatibility source, `import ActualOpenChart`,
under that canonical path. It has no mathematical declaration. The original
contract loads unchanged through this alias. Other objects are read-only
inherited links; the new alias output is a regular file owned by this scope.
The reproducible compatibility helper refuses to write through inherited
symlinks. No frozen producer was rebuilt or overwritten.

This is author verification. No independent semantic milestone review is
claimed. Earlier failed development attempts are preserved locally and do
not count as successful evidence.

## Precise next consumer and remaining obligations

The geometric contract is now available for the actual top-cell stage after
the low-index finite prefix. To get the full original strict relative
comparison, the next consumer still needs a jointly continuous source-isotopy
and its inverse, fixed on the same full outer-trace neighborhood, and the
actual formal pullback/whole-prescribed-homotopy compatibility along that
isotopy. A lone homeomorphism is not silently treated as that data.

The compact-support library already has
`exists_homeomorph_extension_family_of_isOpenEmbedding`; its continuous
family inputs have not been supplied by this packet. No unproved sphere or
whole-four-ball differential equivalence may be substituted for this remaining
consumer. Global immersion, smoothing, and Freedman remain unproved here.


## Source reuse correction (2026-10-19)

The historical next-producer description above is superseded by
`research/git_codex/original_punctured_topcell_comparison/SOURCE_REUSE_CORRECTION.md`.
DeepSeek DS025/26/27 already supply the main shell geometry, actual ambient
isotopy and original formal source pullback. Codex d4277761 primarily supplies
original-contract module identity and the inner-boundary strengthening; do not
double-count the main geometry. The next genuine consumer is the point-parameter
whole-cell-formal-input shell comparison retaining the entire original hOld,
using the existing exact-edge strictification. It is not yet proved.
