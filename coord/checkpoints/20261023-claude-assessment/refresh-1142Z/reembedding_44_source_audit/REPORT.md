# CX-ACTUAL-REEMBEDDING-44-SPEC — source and type boundary

Status: **FULL 4.4 TARGET NOT FROZEN; exact missing definitions identified.**
This is a bounded source/specification result, not a new mathematical proof.
No Lean theorem, weakened replacement for 4.4, or compiled existence claim is
introduced by this packet. The original theorem remains unproved in this project.

## Finding that changes the immediate task order

A strong deformation retraction of the whole finite `Stage` is **not an explicit
input of Freedman's proof of Theorem 4.4**. It is potentially useful topology,
but completing it must not by itself be counted as closing a 4.4 prerequisite.

The actual proof, printed pp.391–392, extracted lines 1472–1484, is:

1. Apply Theorem 4.3 to the upper five stages of the six-stage tower.
2. Use its complement-inclusion fundamental-group isomorphism and Lemma 4.1
   to make the second-stage small linking circle null-homotopic in the required
   complement.
3. Deduce nullity of the upper tower generators there.
4. Apply the Addendum to Theorem 3.2 in the original ambient manifold minus a
   neighborhood of the lower two-stage spine, then restore the lower stages.

However, an upstream geometric ingredient of **4.3** really does use a
multi-stage mapping-cylinder structure. Printed p.389, lines 1357–1368, uses
intermediate copies of the boundary and the embedded annular shadow of an
attaching circle; general position and the Addendum to Lemma 3.1 then control
those annuli after the preceding reembeddings. An arbitrary SDR provides
neither those boundary levels nor embedded annular shadows, nor their smooth
general-position properties. The relevant next structure is not interchangeable
with a generic whole-Stage SDR.

This reading is specific to the cited proof; it does not prove that no alternative
formal proof could use an SDR.

## What the paper actually asks for

Source: `research/sources/freedman1982.pdf` and its existing extracted text.
Printed page references, rather than OCR symbols, govern the statement.

| Requirement | Exact source | Consequence for a faithful target |
|---|---|---|
| Zero-framed attachments along the specified simple linking circles | p.378, text 926–935; p.381, 1028–1033 | A signed incidence tree and a normal winding calculation alone are not the smooth zero-framed tower certification. |
| Smooth category and normal-crossing immersed surfaces | p.381, 1039–1041 | `IsClosedEmbedding` of topological carriers is insufficient for the source theorem's category. |
| Common negative attaching face, exact boundary intersection | p.385, 1216–1218 | Need the actual full physical boundaries of both finite towers, not just the retained root marking. |
| Cores together with connecting mapping cylinders | p.379, 945–954; p.385, 1218–1221 | `C1–3` is not merely a union of three core disks. |
| Six-stage old tower, seven-stage new tower, same lower three-stage spine | p.386, 1242–1244 | The new tree may differ; an external successor `Stage T 5 → Stage T 6` does not solve an embedding in the opposite direction. |
| Isomorphism induced by the literal inclusion of complements | p.386, 1244–1253 | An abstract isomorphism of two groups does not suffice. Basepoint conventions and a non-vacuous complement must be explicit. |
| First two zero framings are essential to the complement calculation used here | p.387, 1273–1296 | One cannot replace this by a corrected normal count without identifying the Kirby framing convention. |

The earliest definitional certification gap is the **same actual finite Stage as
a smooth four-manifold with its physical boundary and specified smooth attaching
data**. The original single-block topological atlas already exists; this is not
a claim of zero manifold infrastructure. Kirby zero-framing correspondence is a
separate, essential gap in identifying the same object as the paper's tower.
Piecewise-smooth mapping-cylinder geometry is an additional upstream proof input
for the annulus construction, after that category and boundary are available.

## Existing actual objects — do not redo these

All locations below are relative to the `codex-desk` worktree. “Exists” means
actual source declarations were read. This packet did not recompile suppliers or
perform a new independent audit of their full dependency closures.

| Actual source / declaration | Existing content | Limit relevant to 4.4 |
|---|---|---|
| `actual_corrected_infinite_casson/source/CorrectedFiniteStagesTarget.lean:15–31`, `Stage` | Original blocks of levels `0..N`, quotiented by the original corrected seams; no terminal caps | Topological carrier; this file does not certify smooth structure or full physical boundary |
| `CorrectedStageSystem.lean:19,39,52` | `stageMap`, its closed embedding, full `stageRootMark` | Retained root face is not the entire physical boundary |
| `CorrectedFiniteConsumers.lean:13,29,46` | Whole-parameter corrected seam, closed block embeddings, actual root-block homeomorphism | These are quotient/marking identities, not smooth transition-map theorems |
| `actual_stage_connecting_spine/source/StageConnectingTarget.lean:14–59` | Actual connecting cylinders, their quotient inclusions, `connectingSpine` containing all actual cores and connecting rays | No smooth regular-neighborhood or intermediate-boundary-level theorem is supplied by this type |
| `stable435/formal/Poincare4D/FiniteKinkBoundaryAtlas.lean:13,46,65,80` | Complete single-block half-space charts, physical boundary equality, `IsManifold (𝓡∂ 4) 0` | Explicitly topological regularity `0`, not `∞`; does not produce the multi-block Stage atlas |
| `actual_kinky_block_mapping_cylinder/source/KinkyBlockCylinderMain.lean:16–38` | Original signed block mapping-cylinder realization with full negative-face image, corner and core formulas | Proves the unchanged **topological prefix** target, not piecewise smoothness |
| `actual_reembedding_contract/source/ReembeddingCoreTarget.lean:25–67` | Original closure-defined positive boundary, negative face, edge, and exact MC presentation fields | The old header's “connecting cylinders absent” is historical; actual connecting cylinders now exist. Smoothness is still absent from the fields |
| `actual_block_negative_face_collapse/source/BlockNegativeCollapseMain.lean` | Actual block SDR fixing the full core and full corrected negative face | Not an annular-shadow or complement-π₁ theorem |
| `actual_two_block_relative_collapse/source/TwoBlockCollapseTarget.lean:15–29` | Actual complete two-block attachment and relative core/connector spine target | Its SDR is not a multi-stage smooth mapping-cylinder presentation |

Supplier pins already available to the project: actual finite carriers
`237efa5357528f89818a110de24eb6e503389e6f`; stage connecting-spine packet
`97ec805eb123d9703354ea40a0e5955838ad8120`; single-block MC
`dbd9f7237b4abe6dd075ef2f7838fe348f081f9b`; full-negative-face collapse
`850492356ea749f4be87c46b102ac99e95663cc3`.

## Minimal missing definitions, rather than a weakened theorem

1. A physical-boundary/atlas certification on the **original `Stage T N`**,
   preserving the original block inclusions and seams. The local attachment
   corners need an explicit treatment; declaring a set to be “the boundary” is
   not enough. Smooth compatibility or a specified rounded smooth realization
   must be connected to that same carrier and its marked faces.
2. The original attachments as smooth framed embeddings, with the normal
   parameterization identified with the paper's Kirby zero framing. In
   `FiniteCorrectedOuterMark.lean:5–8`, the existing source expressly says that
   it does **not** identify a parent's Kirby zero framing. Its correction and
   `normalIndex` identities, lines 21–27, must not be silently relabeled.
3. Piecewise-smooth finite-spine/MC data on the same tower, with enough regular
   boundary-level and attaching-circle geometry for the p.389 annular-shadow
   argument. The local topological MC and SDRs already proved are genuine
   suppliers, but do not fill these fields automatically.

No existence of the requested reembedding should be stored as a field of the
input structure. Likewise, no “has the required complement isomorphism” field
may be used to make its own producer tautological.

For definitions (1)–(2), the nearest executable leaf is isolated in
`NEXT_LEAF.md`. It is one original-seam chart theorem, not an open-ended request
to rebuild all differential topology.

## Precise target map once those definitions exist

The existing indexing is zero-based: printed old `T6` is `Stage T 5`; printed
new `T7` is `Stage T' 6`. The lower three-stage spine is the image of
`connectingSpine T 2` under `stageMap T (2 ≤ 5)`, and similarly for `T'`.
The first core is the image of the actual root `coreDisk` under `stageBlock`.
These are existing literal objects, not a new favorable spine definition.

The output must existentially choose `T'` and a smooth embedding of its actual
seven-stage carrier into the old six-stage carrier, preserve the lower spine as
an equality of subsets in the old carrier, and satisfy both full negative-face
equality and the exact physical-boundary intersection condition. Do not demand
syntactic equality of the new and old signed trees merely to make preservation
typecheck; the source permits reembedding. Any stronger pointwise marking
requirement must be justified separately, not attributed to the printed theorem.

The required group homomorphism is induced by the literal inclusion
`(Stage T 5 \ range e) → (Stage T 5 \ firstCore T)`; preservation must first show
the first core lies in `range e`. Mathlib already supplies
`FundamentalGroup.map` (`AlgebraicTopology/FundamentalGroupoid/FundamentalGroup.lean:76`).
Its bijectivity must be on this map, with explicit basepoint/nonemptiness or the
corresponding groupoid formulation. This missing geometry cannot be replaced
by an arbitrary group-equivalence witness.

`StageConnectingResident.oneBranch` is an actual signed-tree inhabitant, so the
bare six-level model carrier is not empty by design. It is **not** a witness of
the still-unbuilt smooth, zero-framed 4.4 input certification. No full-input
nonvacuity claim or “complete Target compiled” claim is made here.

## Evidence boundary and disposition

The bounded source reads covered the paper passages above and the immediate
carrier, marking, single-block atlas, MC, and connecting-spine suppliers. The
absence claims are interface gaps in those inspected suppliers, not the result
of an exhaustive search of every research branch. No supplier source was edited.
No compile or axiom audit was run because no Lean source was added. The author
previously wrote the local plumbing-cylinder supplier and relative-collapse
consumers; this is a specification investigation, not an independent whole-project
review. Percentage completion and proof-route decisions belong to the root's
separate evidence ledger.
