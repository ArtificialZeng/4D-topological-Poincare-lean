# REPORT — CL-ACTUAL-FINITE-SMOOTH-IMAGE-TRANSPORT

- Contract: integration `fe8322bde`.
- Author: Claude-Q (`agent/claude-q`), exclusive scope `research/git_claude/actual_finite_smooth_image_transport/`.
- Commits: ACK `579c9184f`, freeze `40f9ad226` (committed BEFORE the proof), proof `bce3e76d3`.
- Status: AUTHOR_VERIFIED. No independent semantic acceptance.

## Theorem

`Poincare4D.ActualFiniteSmoothImageTransportProof.finiteSmoothImageTransportTarget_holds :
Poincare4D.ActualFiniteSmoothImageTransportNext.finiteSmoothImageTransportTarget`
(`source/FiniteSmoothImageTransport.lean:33`). The named raw consumer is `exact_consumer` (`:93`).

**Inputs:**
- original `n`, `sign`; a generic normed `E : Type`; a finite `ι : Type`;
- charts `c j`;
- compact `D j` and C∞ `f j`, with `hfs : f j '' D j ⊆ sourceSet (c j)`.

Write `A := ⋃ j, chartMap sign (c j) '' (Subtype.val ⁻¹' (f j '' D j))`, taken literally.

1. `IsCompact A`, with no ambient compactness premise.
2. For every `H : ℝ → X ≃ₜ X` with `ActualFiniteChartRelativeAvoidance.SmoothChartTransport sign H` there exist
   `c' : ι × Bool → ChartIndex n`, `D' : ι × Bool → Set E`, `g : ι × Bool → ℝ × E → Ambient`,
   `hD' : D' jb ⊆ D jb.1` and `hg : g jb (t,x) ∈ sourceSet (c' jb)` such that:
   - `D' jb` is compact, and `⋃ b, D' (j,b) = D j` EXACTLY;
   - `g jb` is C∞ jointly in time and source;
   - for EVERY `t : ℝ` and `x ∈ D' jb`:
     `chartMap (c' jb) ⟨g jb (t,x),_⟩ = H t (chartMap (c jb.1) ⟨f jb.1 x,_⟩)`;
   - for EVERY `t`: `⋃ jb, chartMap (c' jb) '' (val⁻¹' ((g jb (t,·)) '' D' jb)) = H t '' A`;
   - every slice `x ↦ g jb (t,x)` is C∞, with compact domain `D' jb`;
   - `H t '' A` is compact.

There is no reparametrization and no image or compactness assumption. `SmoothChartTransport sign H` is root's EXPLICIT
local producer output, not a claim about arbitrary homeomorphisms. `E = ℝ` (current arcs), `E = ℝ×ℝ`, empty `D j`
and empty `ι` are all covered.

**NOT claimed:** that the at-most-two-piece class `SmoothChartTransport` is closed under arbitrary composition. The
output is the one-step reindexing by `ι × Bool`. After each step root reindexes the current pieces (`ι × Bool` is
finite) and applies the next step's own `SmoothChartTransport`.

## Proof

- **Compactness.** `f j '' D j` is compact. Its subtype preimage in `sourceSet (c j)` is compact (`Subtype.isCompact_iff`,
  `image_preimage_coe`, `inter_eq_right`), so the chart image is compact (`isCompact_chartImage` `:25`). Finite unions
  are compact by `isCompact_iUnion`, and `H t '' A` is compact as a continuous image.
- **Family.** Apply `SmoothChartTransport` to EACH original piece `(c j, D j, f j)` and choose its `Bool`-indexed data
  (`Classical.choose`). Then `c' (j,b)`, `D' (j,b)` and `g (j,b)` are the choices. The marks are the producer's own,
  read with the original source proof.
- **Exact image.**
  - `⊆`: each chart image point is `H t` of an original chart point in `A`.
  - `⊇`: each `H t a`, `a = chartMap (c j) ⟨f j x,_⟩`, has `x ∈ D' (j,b)` for some `b` by the exact split. Its mark then
    gives the chart image point.
- **Slices.** `(g jb).comp (const × id)` is C∞.

There is no obstruction. The target needed no change.

## Evidence

- **Official 4.35 builds** (root `06e3707c9`'s `actual_finite_chart_relative_avoidance` LEAN_PATH verbatim, own objects
  prepended). All exit 0, zero warnings:

  | build | source sha256 | olean sha256 |
  |---|---|---|
  | Target-001 | `018e41e6…` | `571a6c1e…` |
  | Raw-001 | `eca75559…` | `a788c009…` |
  | Proof-001 | `005f0a15…` | `8db4848d…` |
  | Gate-001 | `19a796b2…` | `a4cf8306…` |

  Each receipt's source and olean hash equals the live file.
- **Gate-001**, derived from my `e95956e5f` gate:
  - ALL7 owned declarations (private 0, generated 1);
  - every owned declaration std3, with no owned axiom, unsafe, partial or implementedBy declaration;
  - closure 28,270, no unsafe constant;
  - `@exactRaw`;
  - 6 direct USES: `SmoothChartTransport`, `chartMap`, `isOpenEmbedding_chartMap`, `Subtype.isCompact_iff`,
    `isCompact_iUnion`, `ContDiff.comp`.
- **Efficiency clause.** There is no whitelist, census or rebuild.
  - The ONE direct pin is root `06e3707c9` `FiniteChartRegularTarget` (which defines `SmoothChartTransport`): its olean
    equals receipt `FiniteChartRegularTarget-002`, and its source equals both the commit blob and the live file.
- **Probes.** `PROBE_PROVENANCE.md`; runs 001–003, all passing, all retained.

## Not claimed

- target-core clearing, protection relations and finite composition (root);
- at-most-two closure;
- changed-`C_j` arcs;
- framing, 4.2/4.3, infinite Casson, DET;
- the original theorem, which is OPEN.

Ultracode's multi-agent workflow was not used: the contract and the standing rules forbid new models and agents.
