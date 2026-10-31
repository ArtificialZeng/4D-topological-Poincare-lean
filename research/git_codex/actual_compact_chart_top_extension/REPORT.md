# Pure TOP compact partial-chart family extension

Task `CX-COMPACT-CHART-TOP-EXTENSION-20261101`, exclusive new scope
`research/git_codex/actual_compact_chart_top_extension` in codex-desk. Root owns
Git proof/handoff commits. No child commits, other-scope source writes or new
agents; all historical checkpoints/WIP are preserved.

## Exact result

`Poincare4D.ActualCompactChartTopExtension.compactChartTopExtensionTarget_holds`
proves the frozen raw `compactChartTopExtensionTarget` in module
`CompactChartTopMain`.

E, X and parameter P are arbitrary topological types; only X is assumed T2.
Inputs are an actual `OpenPartialHomeomorph E X`, homeomorphisms `Phi : P → E ≃ₜ E`,
joint continuity of forward/inverse evaluation, a compact K inside the actual
chart source, and forward identity outside K. There are **no norm, manifold or
smoothness hypotheses** and no successful source-preservation or extension input.
Inverse fixation outside K is derived, not assumed.

The output `CompactChartTopData e Phi K` supplies homeomorphisms on the **same X**
with joint forward/inverse continuity, the exact all-source conjugation equations,
the literal `OpenPartialHomeomorph.extendById` formulas in both directions,
source/K invariance in both directions, identity at every parameter where Phi is
identity, and fixation of coordinate fixed points in both physical directions.
Its common compact closed support bound is the literal `e '' K`, contained in
the actual chart target, with both directions the identity outside it. It does
not assert that every point of that bound moves or that it is minimal support.

The real downstream consumer is root's `CX-SAME-G-MARKED-RADIAL-GAUGE`, whose
radial normalization need only be TOP at normal zero. Root was notified as soon
as Main001 actually compiled, before ordinary review or final packet assembly.
This generic packet does not manufacture the actual geometric marked support,
cap/g protection or actual radial family; the original consumer supplies those.

## Reuse and the genuinely missing bridge

Actual inspection found a complete existing TOP family supplier:
`DifferentialGeometry.Topology.exists_homeomorph_extension_family_of_isOpenEmbedding`
in `DifferentialGeometry/Topology/Homeomorph/CompactSupportExtension.lean`.
It already provides joint forward/inverse continuity and identity preservation.
Its frontier/gluing argument is reused, not duplicated.

The new bridge derives preservation from forward off-K fixation, restricts Phi
to the actual chart source with `Homeomorph.subtype`, proves joint continuity
on that source, lifts the actual compact K to the source subtype, and uses the
existing `e.isOpenEmbedding_restrict` as the actual open embedding. Its support
image is proved **exactly equal** to `e '' K`. The remaining exact partial-chart,
inverse and fixed-point equations are derived from that actual extension.

The already compiled pure set lemma
`ActualCompactChartAmbientExtension.coordinate_preserves_carrier` is reused.
Although its module also contains earlier smooth helpers, this leaf has no
smooth hypotheses. The final real dependency audit explicitly rejects any use
of `PartialDiffeomorph.exists_diffeomorph_family_extension`, which is hardcoded
to infinity and is unsuitable for the TOP radial gauge. That infinity theorem
is **absent from the actual proof closure**.

## Frozen raw and verification

Raw Target001 compiled with zero warnings and was host-frozen at
`3df653c2d97f5abcebf6433b5d4a2ff70739ec2d` before Core compilation. It remains
unchanged. All four final modules compiled with **zero warnings**:

| Module | Successful receipt |
|---|---|
| CompactChartTopTarget | build/CompactChartTopTarget-001.json |
| CompactChartTopCore | build/CompactChartTopCore-002.json |
| CompactChartTopMain | build/CompactChartTopMain-001.json |
| AuditCompactChartTop | build/AuditCompactChartTop-001.json |

Final gate: **ALL47 / private0 / generated4 / closure3043 / std3**;
11 required actual suppliers and 1 exact frozen raw. Source-bound verifier:
**PASS4ZERO**. Every owned declaration, including generated/internal declarations,
is checked. The gate rejects owned axioms, unsafe/partial definitions and
implemented-by substitutions, checks the exact frozen raw type and actual
supplier closure, and permits only propext, Classical.choice and Quot.sound.

VERIFICATION binds actual sources, snapshots, logs, environments, guarded wrapper
and effective objects. The existing DG TOP family and extendById cache providers
are pinned to actual source/library Git/effective resolved object/Lake trace;
they were not rebuilt or replaced. The reused pure set leaf is bound to its
actual successful source/object receipt and fixed Git source.

The previous compact ambient environment was inherited unchanged with only
new owned objects prepended. Explicit aliases and official Lean 4.35 limits are
unchanged: **240 seconds / 8 GiB / 8,000,000 heartbeats**. No library-wide rebuild,
provider shadowing or hash census was performed.

Core001's ordinary redundant Subtype.ext and unused parameter-topology lints are
retained in its source snapshot/log/receipt. Core002 uses explicit Homeomorph.ext
and scopes the parameter topology to joint-continuity lemmas. No raw weakening,
guard change or unchanged killed retry occurred.

## Remaining gaps

This exact generic TOP extension task is complete as an author-compiled candidate.
Independent mathematical semantic acceptance remains distinct and pending.
The packet claims no actual geometric radial support, global cap/g fixation,
zero framing, relative round standard block, Whitney/DET, infinite Casson
standardness/controlled shrinking, actual handle cancellation or full Poincare
theorem. Root owns the actual downstream instantiation and later exact tasks.
The child stops after handing off this packet.
