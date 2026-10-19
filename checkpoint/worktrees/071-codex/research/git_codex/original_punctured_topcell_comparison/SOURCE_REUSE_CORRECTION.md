# Source reuse correction and exact next consumer

This correction supersedes the original packet's description of the next missing
source-isotopy producer. It preserves the earlier source and validation records.

## Attribution and duplicate accounting

* DeepSeek DS025, proof `71be4ba9`, handoff `674ccabc`, already proves the original
  supported top-cell shell geometry in `TopCellShell.lean`. Its source repeats the
  original shell-contract declaration because of the historical canonical/short
  import collision.
* DeepSeek DS026, proof `3992e49f` and committed-import repair `fedd5d67`, already
  constructs the actual jointly continuous source isotopy and inverse. It fixes
  one common open neighborhood of the whole original trace and has common
  compact support inside the original cell. It reuses Alexander's trick and
  compact-support family extension. This is not a missing producer.
* DeepSeek DS027 final assembly `a6d01709c21be5e247d655dfccab72c5b94c5dde`
  (`FinalAssembly.lean`, `DS027.ds027_final`) actually calls DS026 and combines
  the same chart/isotopy/endpoint shell inclusion with the original formal
  microbundle pullback. Its two physical tangent coordinates both move.
  Time zero agrees with the original datum; the entire trace remains stationary.
* Codex `d42777613ee9b6b34e33a6d51ac399f525fd1c62` imports and proves the frozen
  **original** `Contract.olean` declaration without redeclaration, and strengthens
  the compression to the closed shell obtained by removing an **open** hole,
  including the inner radius boundary. The main shell geometry overlaps DS025.
  Do not count it as another closed mathematical node or assign the prior
  isotopy/formal pullback contribution to Codex.

No DS producer was recompiled during this correction. The conclusions above are
bounded source inspection, using the authors' recorded kernel/axiom receipts;
they are not a new independent kernel-validation claim.

## Exact remaining original consumer

The actual S2 finite-stage consumer has an original formal datum on a neighborhood
of the **whole actual cell**, obtained by restriction of its global formal input.
Use that fact explicitly. For original `R,s`, let `C` be the original derived
cell and `A = lowerTrace R s`. Given actual regular `fOld` near `A`, formal `Φ`
near `C`, and the entire prescribed original interval germ `hOld` with endpoints
`d fOld` and `Φ|A`, produce the DS026 original chart `c`, the shell
`S = C \ c '' closedBall 0 ρ`, an actual regular germ `f` near `S`, and a formal
interval germ `H` near `S`, such that

* `f|A = fOld`;
* `H(0) = d f`, with the actual microbundle differential;
* `H(1) = Φ|S`;
* `H|A = hOld`, as the **entire original parameterized germ**, not merely its
  endpoint pair or its homotopy class.

The final theorem name must say `whole_cell_formal_input`. It must retain the
same original chart/cell/trace and the original endpoint maps. It must not assume
sphere or whole-four-ball differential equivalence, desired regular realization,
or a strict-comparison conclusion as an input. Representative equality means
agreement on a produced common open spatial neighborhood and common open tangent
source, never an unsupported assertion on every point of an old domain.

This is the original consumer's available input, not a theorem for arbitrary
formal data defined only near a previously fixed shell. DS027 requires a domain
containing the whole cell. The latter stronger shell-only statement would need
additional all-time domain control, which its current signature does not supply.

## Strictification route using existing proofs

Naively concatenating a pulled-back old path with a stationary-on-trace source
path does **not** preserve `hOld` pointwise: its trace is a sped-up old path plus
a constant tail. The existing `StrictRelativeComparison` contract explicitly
requires equality of the whole homotopy map, so that shortcut is invalid.

For `m=0`, the existing exact-edge machinery avoids this problem:

1. Choose the DS026 trace neighborhood inside the common representative domains
   and endpoint agreement witnesses of `fOld`, `hOld`, and `Φ|A`. Pull `fOld` and
   `hOld` back along the actual endpoint homeomorphism. Its fixed open trace
   neighborhood supplies literal original trace agreement; the source-chart
   differential theorem supplies the actual initial differential endpoint.
2. Use DS027's actual source pullback of `Φ` to obtain the path from `Φ` to the
   endpoint pullback. Its trace is the constant original formal germ. Take its
   inverse at the fundamental-groupoid level and compose with the pulled old path.
3. `LashofKanRepresentatives.homMk_surjective` (or its composite-triangle
   helper) supplies a real edge representing that composite in `formal(S)`.
   Its image under restriction has exactly the fundamental-groupoid class of
   the original `hOld` edge, because the second projected path is constant.
4. `LashofFormalGermSSet.formal_restriction_fibration hAS hAclosed` applies to
   the **original** formal objects: the trace is closed, and the larger shell
   may be arbitrary. `LashofKanExactEdge.exists_exact_edge_lift` then changes the
   edge to project literally to the original chosen edge, preserving both lifted
   endpoints. No regular-shell fibration or sphere differential equivalence is
   needed for this point-parameter route.
5. Use the already-proved `intervalCoordinate` / `intervalSimplex` inverse laws
   to return to the original interval and the common-witness extraction APIs
   for actual representatives. This avoids general simplex/prism realization.

Relevant exact sources: `comparison_lifting/KanExactEdge.lean`,
`comparison_lifting/KanSingleEdge.lean`, `formal_kan/FormalRestrictionFibration.lean`,
`formal_source_chart/SourceChartDifferential.lean`,
`point_relative_representatives/IntervalCoordinateMaps.lean`.

This is a source-checked implementation route, not a completed new terminal.
Root has authorized implementing this exact consumer next in this same scope.


## Implementation update: strict original consumer now proved

The exact consumer above is complete in `ActualShellComparison.lean`; its final
shell is the strengthened closed shell `C \ c '' ball 0 ρ`. DS026 uses `ρ/2`
only as an internal inclusion argument; the output hole remains the original
radius-`ρ` open ball in the same chart. The earlier discussion of a still-missing
consumer and fundamental-groupoid exact-edge route is historical.

The proof uses the shorter direct outer-horn route: the pulled old edge and the
DS027 edge share their endpoint; the latter projects to a literally constant
edge. A single `Λ[2,2]` lift for the existing actual formal restriction fibration
over `σ₁ ≫ old` supplies an edge projecting **exactly** to `old`, with both
endpoints retained. The existing interval-coordinate inverse maps return the
original full time interval. No sphere differential equivalence or regular
shell restriction fibration is required.

See `consumer-verification.json` for the actual official-4.35 success receipts
and 16 standard-axiom queries. DeepSeek's geometric/isotopy/formal-pullback
attribution and the prohibition on double-counting d427 geometry are unchanged.
