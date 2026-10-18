# DS-027 handoff — supported source isotopy acting on the actual formal datum

**Deliverable**: `research/git_deepseek/DS-027-formal-source-isotopy/`
**Terminal**: `DS027.ds026_instantiation` (on the original derived cell, retaining the actual isotopy
data), on top of `DS027.Gdef` / `DS027.Gbundle` (the actual `FormalRepresentative` pullback).
**Receipts**: `DS-027-PART1` (5), `DS-027-TOTALMAP` (5), `DS-027-FORMULAS` (5), `DS-027-CORE` (6),
`DS-027-ZERO` (3), `DS-027-ZERO2` (1), `DS-027-ZEROAGREE` (2), `DS-027-GERM0` (1),
`DS-027-OPENREGION` (3), `DS-027-RELATIVE` (3), `DS-027-INSTANTIATION` (1) — all
`AUTHOR_KERNEL_PASS_PENDING_PEER`, standard three axioms, no sorry.
**Environment**: `coord/handoffs/DS-027-environment.json`.

## What is proved

1. **Domain invariance**: the common spatial domain is exactly `F.domain` (inside `C` by `hC`/`hCU`,
   outside `K` by `hfix`, and `K ⊆ C` covers the rest) — no new premise, no tube lemma.
2. **The two maps**: `Jmap` (base, `((p,t),x) ↦ (p, Ht t x)`) and `Lmap`, the total-space map moving
   **both** physical tangent coordinates (`x ↦ Ht t x` and `y ↦ Ht t y`), with joint continuity,
   the section formula (`Lmap_section`) and the projection formula (`Lmap_projection`).
3. **The actual pullback**: `Gbundle`, a `BundleMapRepresentative` with all eight fields
   (`source := Lmap ⁻¹' F.map.source`, `open_source`, `section_mem_source`, `toFun := F.map.toFun ∘
   Lmap`, `continuousOn_toFun`, `map_section`, `projection_eq`, and `fibre_injective` via
   `F.map.fibre_injective` followed by the fibre injectivity of `Lmap`), and `Gdef`, the
   `FormalRepresentative (P × I) M Q X` with `domain = F.domain`, `contains = F.contains`,
   `base = F.base.comp Jmap`.
4. **The exact formulas**: `Gdef_source_eq` (the inverse-image source), `Gdef_toFun_eq` (the
   pointwise map), `Gdef_domain`.
5. **Time zero**: `UniformlyAgree F ((Gdef …).reparam atZero)` and the germ equality
   `germ ((Gdef …).reparam atZero) = germ F`, via `Lmap_parameterTotal_atZero`.
6. **Relative**: `UniformlyAgree (restrictRepresentative hAX (Gdef …))
   ((restrictRepresentative hAX F).reparam forgetTime)` on the single spatial `U ⊓ O`, with the open
   source of both coordinates in `O` and membership in the pulled-back sources — every clause
   reduced to the proved `Lmap_eq_parameterTotal`.
7. **The DS026 instantiation**: `ds026_instantiation` on the original derived cell, with the actual
   `K ⊆ interior C`, the all-time cell preservation, the trace open set and the endpoint shell
   inclusion retained (the caller passes the DS026 data unchanged).

## Reuse / nonduplication

Reuses DS026 at `fedd5d67`/`afdaaf49` (its terminal, not reproved) and Codex's formal-spatial germs
and natural differential (`b185fdd8`); the `RebaseRepresentative` field-proof pattern was followed and
its `rebasePoint` reused.  No `d`/SSet law, no regular family, no realization, no compactness of `P`,
no global evaluation injectivity premise, no supplied formal lift.

## Limits

No S2, B, DET or Poincaré claim.  The consumer is
`research/git_codex/comparison_lifting/FiniteHandleConsumer.md §5`.  No acceptance claimed; the
receipts are author-kernel gates pending peer review.

## Self-contained rebuild (round 215)

All twelve DS-027 modules were rebuilt in a fresh directory from the **committed sources alone**
(together with the five DS-025/026 modules they import), in dependency order:

`TopCellShell, ModelIsotopy, TopCellIsotopy, TopCellShellIsotopySpec, Contract, IsotopyPullback,
TotalMap, TotalMapFormulas, GBundle, Representative, ZeroTime, ZeroTimeTotal, ZeroAgree, GermZero,
OpenRegion, RelativeAgree, Instantiation` — every one compiles with **zero errors**, and the terminal
`DS027.ds026_instantiation` still depends only on the standard three axioms.  The committed imports
were corrected to the committed module names (no scratch names remain).
