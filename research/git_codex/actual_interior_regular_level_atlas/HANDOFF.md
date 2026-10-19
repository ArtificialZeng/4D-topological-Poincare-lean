# Native-interior regular-level atlas — actual proof handoff

Proof SHA: `d0aa772dff6813dde9c9fcb1b81586841df334e4` on `agent/codex`.
Owner: Codex subagent `/root/progress_deepseek`.
Scope: this new directory only. No previous architecture, source, percentages,
other agent's worktree, or original Whitney audit was edited.

## Closed actual local input

`Poincare4D.ActualInteriorRegularLevel.levelChartedSpace` constructs an actual
`ChartedSpace Euclidean4 (Level U g t)`, and `level_isManifold` proves its
`IsManifold` structure, where `W=CappedCylinder U` and `Level` is the nested
subtype of the ORIGINAL native interior and ORIGINAL level equation. The actual
`literalLevelHomeomorph` identifies it, pointwise and topologically, with
`{x : W // I_native.IsInteriorPoint x ∧ g x=t}`.

`natural_inclusion_continuous`, `natural_inclusion_isEmbedding`, and
`natural_inclusion_smooth` concern the literal inclusion into that same W.
`actual_local_chart` supplies an original-point-containing open four-dimensional
chart. Inputs are the original smooth base atlas, native smooth `g`, and native
regularity on that original interior level. No whole-W boundaryless assumption,
chart certificate, substitute four-manifold, good group, disk family or
nonempty/connected-level hypothesis is added.

The reusable foundation is genuine: open-interior Euclidean charts are built
from the ORIGINAL extended charts after proving their targets open, transition
smoothness is proved, native scalar derivatives are preserved, and then the
existing reference regular-level atlas is instantiated on the proved interior
structure. Finite-dimensional vector reindexing is explicit and never changes
the working topology or points.

## Actual verification

Official Lean4.35 latest source receipts:
`InteriorEuclideanAtlas-006`, `InteriorRestrictionAtlas-002`,
`InteriorRegularLevelAtlas-006`, `ActualInteriorRegularLevel-005`, `Audit-001`.
All exit0/zero warnings, exact source SHA matches. All95-owned declarations,
including private and generated ones, were checked transitively against only
`propext`, `Classical.choice`, `Quot.sound`; new owned axioms,
unsafe/partial/implemented-by replacements are rejected. See `verification.json`
and actual logs; source code uses no stub, sorry or new mathematical axiom.

`prepare_overlay.py` only links the existing immutable canonical reference bank
and the exact preexisting CriticalPoint object recorded in `OVERLAY.json`.
No old reference source/object was modified or rebuilt. Failed cache-resolution
and elaboration attempts remain in `build/`. Independent semantic review is
pending; no human-expert confirmation is asserted.

## Explicit remaining obligations

This closes the local regular-level atlas portion of Whitney audit W02. It does
not identify the intended connected middle level of the actual handle
configuration or prove its group is trivial/good; no boundary, actual disk/dual-
sphere/intersection/framing/negligible-complement packet is produced. It does not
close complete DET applicability, Whitney moves, 2/3 cancellation, proper product,
Casson standardness or original Poincare. Consumers must preserve these boundaries.
