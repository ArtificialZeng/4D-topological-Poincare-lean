# Uniform actual one-handle addition, indices 0..4

## Shared physical geometry selected before implementation

Use E4=`Fin 4 → ℝ` with its native sup norm. For k:Fin5, the compact
source rectangle has bound1 in coordinates i<k and bound4 otherwise. The
target block constrains exactly i<k by bound1. Attaching sides mean that some
such coordinate has absolute value1; the complete source boundary means
that any coordinate attains its respective1/4 bound. The central handle
constrains every remaining coordinate by1, retaining ALL side coordinates.
At k=0 the attaching set is empty and this is the actual radius4 four-cube;
at k=4 the target and source are the same entire radius1 cube and the core is
its whole source. No zero-dimensional free-boundary artifact is introduced.

A positive diagonal coordinate map identifies the source rectangle with the
actual unit sup-norm D4, including its whole boundary. The expanded physical
chart will contain the analogous compact source with free bounds5 (a full
closed sup-cube5 chart is a sufficient explicit geometry hypothesis).

## Actual theorem inventory, not desired inputs

- k0: canonical
  `EdwardsKirbyPeriodization.exists_original_cube_deformation`, in
  `OriginalCubeDeformation.lean:320`. It returns the original Emb4 neighborhood
  and real Ψ, complete original boundary fixation, central cube1, inclusion
  normalization and arbitrary neighborhood control. Reuse, do not reprove.
- k1: canonical
  `EdwardsKirbyRelativeHandle.exists_original_handle_deformation`, in
  `OriginalHandleDeformation.lean:235`, source Side×closedCube3(4), target
  Side×R3; proper attaching-boundary iff and full original boundary retained.
- k2: canonical `EdwardsKirbyMultiHandle.exists_original_indexTwo_deformation`,
  in `IndexTwoDeformation.lean:373`; source SidePair×closedCube2(4).
- k3: frozen accepted raw
  `EdwardsKirbyIndexThree.exists_original_indexThree_deformation`, in
  periodic_lift/resume-007/OriginalIndexThreeDeformation.lean:197; source
  SideTriple×Icc(-4,4), target SideTriple×R. Canonical promotion in progress;
  no new canonical receipt is assumed.
- k4: frozen accepted raw
  `EdwardsKirbyTopHandle.exists_top_index_handle_deformation`, in
  parametric_compactification/resume-008/TopIndexHandleDeformation.lean:323;
  source/target complete cube1. Original surjectivity is proved there; it is
  not an input. Endpoint is inclusion on the entire source.

The common contract is TO BE PRODUCED by these five concrete adapters. No
caller will supply a wanted deformation, local homeomorphism extension,
source reparametrization, image constancy or full-slab certificate.

## Next actual consumer

For each k, the same original h:U→M, where U is open, is continuous/injective
and fixes the old set V. Given a genuine expanded ambient open chart whose
radius5 neighborhood lies in U and whose full attaching-side collar lies in
V, manufacture its raw local embedding in the actual standard neighborhood.
Derive proper-boundary/image control using compact-open smallness, fixed
walls and the injectivity of this SAME h. Produce actual source
reparametrization, extend it by identity, and precompose h. Preserve the full
source boundary and protected D, correct the complete central handle, fix
inclusion, and keep all time/parameters in any prescribed original global
open neighborhood Q. The previous frozen index2 construction establishes the
proof structure; it is not an extra index2-deformation assumption.

## Explicit non-supplied geometry and module identity

An actual closed derived-cell pair does not automatically give the expanded
open chart or its complete fixed attaching collar. Those remain original
geometry inputs to this one-step theorem, to be produced separately from
finite-cell geometry. No arbitrary topological4 manifold triangulation is
asserted.

Keep canonical CompactEmbeddingFamily as the single identity. Raw k3 has a
raw EK dependency tree, whereas raw k4 imports canonical CompactEmbeddingFamily;
loading both indiscriminately duplicates declaration identities. Until the
canonical promotion receipt arrives, implement only the identity-independent
common geometry. Do not edit or import-rewrite any frozen prerequisite.

This directory alone is owned by this task. The preceding five proof sources
and every old source/evidence/canonical path remain read-only.

## Actual final original-map endpoint consumer

`exists_protected_uniform_handle_step` constructs, for each `k : Fin 5`,
an original-topology open parameter neighborhood `P`, a continuous whole-time
`Ψ : C(P × I, C(U,X))`, an actual `Vplus : Opens X`, and
`endpoint : C(P, OriginalEmbeddings U Vplus)`. All five local constructions
are internally consumed by `actualLocalData k`; none is an input certificate.

Besides the expanded open chart and old fixed attaching collar, the finite
geometry supplies `D` on the actual source-boundary trace, `D ⊆ oldV`,
separation of `D` from the image of the **closed** annulus `freeSize ≥ 1`,
and a literal placement of the new actual closed handle `A` in `freeSize < 1`.
The new open fixed region is constructed, not provided:

```
(oldV \ physicalHandle '' {x | 1 ≤ freeSize k x.val})
  ∪ c '' {v | sideSize k v < 1 ∧ freeSize k v < 1}.
```

Its openness uses compactness of the closed annulus and the actual ambient
open chart. Coverage at a side-wall point uses the old attaching collar;
coverage off the side-wall uses the strict chart core. Thus this remains
valid for k=0 (no attaching coordinates) and k=4 (no free coordinates).

The same original h is precomposed with a constructed domain homeomorphism.
Consequently the output is injective at every time, unchanged outside the
carrier interior, unchanged on its complete source boundary, unchanged on
D (indeed equal to the original point there), equal to the physical inclusion
on the whole closed core at time one, normalized at the original inclusion,
and kept inside any prescribed original global compact-open neighborhood Q.
The continuous endpoint has exactly `endpoint p = Ψ(p,1)` and fixes the
constructed open neighborhood of `D ∪ A`, supplying the next actual finite
composition state rather than merely a pointwise closed-handle conclusion.
