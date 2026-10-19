# Actual original top-cell shell geometry

Task: `CX-ORIGINAL-PUNCTURED-TOPCELL-COMPARISON`, geometric subterminal.
Author: Codex. The original shell contract is proved; strict relative formal
comparison is explicitly not claimed by this packet.

## Exact completed consumer

Import `ActualTopcellShell`, namespace `LashofOriginalPuncturedTopcell`:

```lean
theorem topCellShellContract :
  LashofTopCellShellContract.TopCellShellContract E
```

This is the original proposition from
`research/git_codex/top_cell_shell_contract/Contract.lean`, imported unchanged.
The source still only defines the proposition; this new packet proves it.
No desired chart, ambient homeomorphism, shell compression, sphere comparison,
or whole-ball comparison is supplied as a new hypothesis.

`exists_actual_topcell_shell` proves the stronger open-hole version. Given
the original finite combinatorial four-manifold, original five-vertex interior
face, open neighborhood `V` of its whole `lowerTrace`, and prescribed
`0 < ρ < 1/2`, it constructs one actual globally sourced chart `c` such that

- `c '' closedBall 0 1` is the original derived cell;
- `c '' sphere 0 1` is its original whole lower trace;
- the same-chart doubled carrier `c '' closedBall 0 (2*ρ)` lies in that cell's interior;
- an actual ambient homeomorphism `H` preserves that cell and sends the
  **closed shell** `cell \ c '' ball 0 ρ` into `V`;
- `H` is the identity outside the cell's interior;
- `H` is the identity on one actual open neighborhood of the entire original
  lower trace.

The original closed-hole contract follows by restricting the output shell
to `cell \ c '' closedBall 0 ρ`. The small hole is not falsely required to be
setwise preserved by this outward move. The original chart, radius, sphere,
and carrier are never independently reselected in the conclusion.

## Proof and reuse

`SupportedShellCompression` finds an inner collar inside `V` by the maximum
of the norm on the compact complement of `V` in the closed unit ball (with
the origin adjoined for nonemptiness). It then uses the **inverse** of the
existing `exists_radial_compression_supported`. This is an outward shell
move, not the already-proved compression of a whole ball toward its center.

`OriginalChartShell` extends that compactly supported move through the actual
open embedding. Its fixed outer neighborhood is the complement of the
compact image of a strictly smaller concentric ball. The compact support lies
in the interior of the same original unit-ball image. All set identities and
the shell inclusion are proved on those original images.

`ActualTopcellShell` uses the existing all-index expanded derived chart at
`k = 4`. `fourToRound` removes only the zero-dimensional free factor; its
Euclidean4 coordinate is unchanged. Exact ball/core and sphere/trace image
identities connect that produced chart to the original finite complex.

Source: Lashof's Aarhus 1970 notes, printed pp. 305–306, steps 3–4, omit small
open discs about the centers of top-dimensional handles after low-index
extension. Printed pp. 307–309 address their later paths/tubes and ambient
push-off. This packet addresses only the local omitted-top-cell geometry and
does not duplicate the existing original-hole push-off work.

## Import compatibility and original identity

The frozen `Contract.olean` imports canonical
`Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.ActualOpenChart`.
The current proof bank already loads the original declarations under short
module names. Loading both producer trees verbatim gives duplicate declarations.

`compatibility/.../ActualOpenChart.lean` therefore consists solely of
`import ActualOpenChart`. This one-line alias was compiled by official Lean.
It adds no mathematical declaration. The original `Contract.olean` is imported
as-is; the contract is not copied, weakened, or redefined. The compatibility
object directory inherits the existing complete Poincare4D prefix through
read-only links and writes its one new object only to its own regular file.
`build_compatibility.py` refuses to write through inherited directory or object
symlinks. An earlier unused import-bridge experiment remains preserved only as
local development text; it is not part of this proof or its committed source.

## Validation and reproduction

Three mathematical modules, the one-line alias, and the declaration audit
compiled with official Lean 4.35.0, exit 0, zero warnings. All 11 public
scope-owned declarations use only `propext`, `Classical.choice`, and
`Quot.sound`. The audit also prints the exact terminal type, showing the
original contract as its conclusion. Final receipts, commands, loader paths,
source hashes and successful logs are listed in `verification.json`.

```sh
python3 research/git_codex/original_punctured_topcell_comparison/build_compatibility.py
python3 research/git_codex/original_punctured_topcell_comparison/compile.py \
  SupportedShellCompression OriginalChartShell ActualTopcellShell Audit
```

The existing producers were imported rather than rebuilt. This is author
verification, not an independent semantic milestone review.

## Precise remaining boundary

An individual supported homeomorphism does not give the whole prescribed
formal homotopy. The next consumer must supply source-isotopy and actual
formal pullback compatibility, retaining the original outer-boundary formal
homotopy. The existing compact-support extension library has a genuine family
extension theorem, but this packet does not supply its continuous family of
radial homeomorphisms and inverses as an already-proved input.

In particular, no homotopy equivalence of the sphere differential or whole
four-ball differential is assumed or concluded here. This is a necessary
geometric producer for the original top-cell step, not a completed strict
relative comparison, global immersion, smoothing theorem, or Freedman theorem.


## Source reuse correction (2026-10-19)

The historical next-producer description above is superseded by
`research/git_codex/original_punctured_topcell_comparison/SOURCE_REUSE_CORRECTION.md`.
DeepSeek DS025/26/27 already supply the main shell geometry, actual ambient
isotopy and original formal source pullback. Codex d4277761 primarily supplies
original-contract module identity and the inner-boundary strengthening; do not
double-count the main geometry. The next genuine consumer is the point-parameter
whole-cell-formal-input shell comparison retaining the entire original hOld,
using the existing exact-edge strictification. It is not yet proved.


## Actual whole-cell-formal consumer completed (2026-10-19)

`ActualShellComparison.lean` now proves
`LashofOriginalShellComparison.exists_topcell_comparison_whole_cell_formal_input`.
The original regular representative and complete prescribed formal interval on
`lowerTrace R s` are inputs; the formal datum is defined near the whole actual
`derivedNeighborhoodCell R s`. Outputs retain the same chart `c` and the closed
shell `cell \ c '' ball 0 ρ`, including its inner boundary, with original
`f|trace = fOld`, `H(0) = d f`, `H(1) = Φ|shell`, and `H|trace = hOld`.

The regular/formal data are the existing physical microbundle germs. The final
statement assumes neither sphere/whole-four-ball differential equivalence nor
a desired regular lift, isotopy, or comparison theorem. It is the point case,
not a full parameter-prism result. Actual representative extraction and gluing
to an old region are the adjoining consumer's separate responsibility.

DS026 is called at radius `ρ/2` solely so that its shell (which excludes a
closed smaller hole) contains the output closed shell with the **original
open hole of radius `ρ`**. The output hole and same chart are not subsequently
rechosen. DS026/DS027 supply the geometry, jointly continuous isotopy, and formal
physical-pair pullback. They were imported, not reimplemented or recompiled.

New Codex work identifies the actual endpoint pullback/differential, obtains a
common open agreement neighborhood, and fills one outer horn `Λ[2,2]` over the
degenerate 2-simplex on the original old edge. This gives a path with the literal
old restriction. Returning through the inverse interval-coordinate maps retains
the original time parameter, with no accelerated path or constant tail.

Official Lean 4.35.0: seven new mathematical modules plus `ConsumerAudit` pass,
zero warnings. All 16 public declarations have only `propext`, `Classical.choice`,
`Quot.sound`. Exact successful receipts are in `consumer-verification.json`.
This is author verification; assembled semantic review is separate.

Use **consumer-environment.json** and `compile_consumer.py` for this consumer.
Do not combine `ActualTopcellShell` (the original frozen Contract module) with
DS025's historical same-named contract redeclaration in one Lean environment.
The consumer instead imports `OriginalChartShell` and directly uses original
cell/trace types, so no duplicate contract is needed. Existing DS author caches
appear in this saved environment; a portable clean reconstruction is not claimed.

```sh
python3 research/git_codex/original_punctured_topcell_comparison/compile_consumer.py \
  ShellIsotopyEndpoint ShellFixedTrace ShellAgreementNeighborhood ShellPointTime \
  ShellStrictEdge ShellFormalComparison ActualShellComparison ConsumerAudit
```

The next consumer is `original_shell_adjoining/OriginalShellAdjoining.lean`,
which transports the result to the original manifold chart and glues it to the
closed old region, keeping the original old-region interval germ. No global
immersion, smoothing, or original Freedman theorem is claimed by this packet.
