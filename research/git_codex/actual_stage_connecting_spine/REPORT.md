# Actual connecting cylinders in the corrected unfilled Stage

CX-ACTUAL-STAGE-CONNECTING-SPINE. Author: Codex.
Sources: Freedman 1982, printed p.379 (research/sources/freedman1982.txt
lines 945–956), and p.385 (lines 1216–1221). This packet supplies the actual
core-plus-connecting-cylinder portion for each original adjacent block pair.
It does not yet prove the global multi-stage mapping-cylinder or SDR assertion.

## What was checked before constructing the cylinder

The original `CoreFramedTubeBridge.explicitAttachMap` is the literal periodic
BOUNDARY tube, not an isotopic copy pushed into the interior. Its entire image
is in `FiniteKinkBoundary.boundarySet`. The existing actual common-corridor
calculation makes it disjoint from `FiniteChildOuterCollar.collar`; the entire
negative face lies in that collar at time zero. Therefore our
`attach_not_negative` and `attach_mem_positive` prove that every point of the
original parent attaching solid torus belongs to the parent's actual positive
boundary. No successful membership or geometric embedding is an input.

For the child, `correctedMark_mem_core_iff` proves that a point of its entire
corrected solid torus belongs to its actual core if and only if its original
normal parameter is zero. The actual outer normal twist preserves norm and
fixes that zero section. This is the exact restriction needed at the shared
core-circle seam, not an assumption that the full solid torus lies in the core.

## Exact mathematical construction

Namespace `Poincare4D.ActualStageConnectingSpine`.
`connectorProjection sign m k` is the SAME block's actual old endpoint
projection restricted to the original child core circle in the positive boundary.
`Connector sign m k` is its true mapping-cylinder quotient, with the actual
parent core image as base. `connectorIn` uses precisely the parent's original
homotopy run backwards. Its zero fibers are the actual projection fibers.
`isClosedEmbedding_connectorIn` is PROVED using the previously proved positive
ray injection and core avoidance; no fiber-preserving property of the old
homotopy is used.

`TwoCoreSpine T d w` is the ordinary adjunction of the actual child core to this
connector along the actual child core-boundary circle and the connector's free
end. It is not defined as the image of its intended embedding, or by its kernel.
`stageTwoCoreIn` is the actual seam-induced map into `Stage T N`, retaining the
original parent, child, signs, all normal parameters and edge indices.

`stage_core_connector_intersection` proves the crucial exact mixed intersection:
an equality between a child core point and a parent connector point comes from
`InfiniteCorrected.adjacent_block_equal_iff`; the child core condition forces the
original seam's normal parameter to be zero. Injectivity of the actual parent
connector then recovers precisely its free-end point. Together with injectivity
on the two pieces this proves the entire quotient map injective. Compactness
and the original Stage's T2 property give a CLOSED EMBEDDING and the genuine
`twoCoreImageHomeomorph` onto its actual geometric image.

The full frozen target is `stageConnectingSpineTarget`. Its Main theorem proves,
for every original LevelTree, every finite unfilled Stage, and every contained
original parent-child edge:

- closed embeddings of the connecting cylinder and complete two-core adjunction;
- pointwise original parent core, child core and every actual connecting ray;
- the complete original corrected solid-torus seam, not only its central circle;
- the exact image union and inclusion in `connectingSpine T N`.

The latter set contains ALL original core images and ALL original edge
connectors. `stageMap_connector` and `stageMap_twoCore` prove pointwise agreement
when the unfilled truncation is enlarged. No terminal cap is introduced.
`oneBranch_two_block_spine` instantiates the theorem in a genuine two-block
Stage with one positive kink per block, preventing an empty-edge-only reading.

## Scope and remaining work

This supplies real per-edge topological connecting cylinders and their
nontrivial adjacent-core quotient identification. It does not prove that the
entire finite Stage is a mapping cylinder over the resulting global spine,
simultaneous piecewise smooth compatibility, or a relative global deformation
retract. Cross-edge intersections beyond their actual common cores have not been
packaged into a full multi-stage complex theorem here. The parent's separate
fiber-preserving collapse is a possible next supplier, not a premise used here.

The reembedding theorems 4.4/4.5/5.1, complement fundamental-group controls,
design/shrinking, arbitrary geometric Casson-handle correspondence and infinite
standardness, embedded Whitney disks, DET, actual handle cancellation and same-W
product remain unresolved. The original 4D topological Poincare formalization
remains incomplete.

## Verification and provenance

Use `StageConnectingMain` for the complete frozen theorem and
`StageTwoCoreEmbedding` for the concrete map/homeomorphism/intersection API.
Official Lean 4.35.0; eight final modules exited zero with zero warnings.
ALL 65 / PRIVATE 0 / GENERATED 21, with only propext, Classical.choice and
Quot.sound. Exact source-bound receipts are recorded in VERIFICATION.json. Literal raw statement is compared with the frozen
Target, then Lean checks type equality. All failed iterations are retained.
No supplier is rebuilt. No foreign scope is written.

Supplier MC proof dbd9f723 and corrected Stage proof 237efa53 were authored by
this Codex engineer; the signed local cylinder and original Outside cylinder
inside the MC were respectively Codex C and Codex root contributions. This is
author validation, with independent mathematical acceptance separate.
