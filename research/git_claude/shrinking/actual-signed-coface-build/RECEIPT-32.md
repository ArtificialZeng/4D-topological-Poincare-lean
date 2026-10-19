# Compile and axiom receipt 32 — ActualSignedCoface.lean, CP0 + CP1 (CL-ACTUAL-SIGNED-COFACE)

- Source: `research/git_claude/shrinking/ActualSignedCoface.lean`, 328 lines, sha256
  `78c01a5bd40d48d5a41b709e21baf4d7a2a5c6081c9fab9655e36cfb1cf95c46`.
- Packet: integration `9fdb5f7a`, hint `f40628bb`. Imports are unchanged and read-only, from the packet objects:
  - Contract `ActualSignedCofaceContract.lean` (fixed `3a9f383b`), sha256 `93c4636ca87ee5f562f00f4364e59f095af6df3013a4c26624920e0d051f3ba5`.
  - Gate `ActualCofaceNonvacuity.lean` (`7dd975b8`), sha256 `a6304b38185ad4994bf425289381175c067a0de888ca80efd04b621d628c48ce`.
  - Canonical `GeneratorCompressionSphere`, used only for its transitive invariance-of-domain imports.
- Compiler: official Lean 4.35.0 via `actual-signed-coface-build/compile.sh`. It uses the packet environment with Claude's
  own objects prepended. Exit 0. The output (`compile-cp1.txt`) is exactly the two terminal queries, each
  `[propext, Classical.choice, Quot.sound]`. There is no `sorry`, `admit` or `axiom`.
- Deliberate-error control: `ControlCoface-CP1.lean.txt` weakens the boundary step's hypothesis `‖w‖ = normalRadius` to
  `≤`. The compiler gives exit 1 with three errors, and `sorryAx` appears in both terminal queries (`control-cp1.txt`).

## Proved

- **CP1** `coface_boundary_checkpoint : CofaceBoundaryCheckpoint`, for both signs and for every closed coface parameter,
  rim and corners included.
- **CP0** `actualCore_zero_mem_boundary s`: the literal `actualCoface s (0, 0)` lies on `boundarySet 1` and avoids the
  parent attaching torus, for each sign. Its boundary half is derived directly from the boundary step, not from CP1.

## Route (intrinsic boundary; the opaque `finitePair` witness is never evaluated)

1. `norm_base_of_capCoordinates_eq_mark`: `cap_trace`'s own computation shows that a child point equal to its corrected
   attaching mark lies on the child's base sphere `‖x.1‖ = outerRadius`.
2. `isOpen_adjunctionCell_image` (general) gives `isOpen_childPoint_image`: the unglued child region
   `{‖x.1‖ < outerRadius 0}` has an open image in the actual `Filled sign` adjunction quotient. The proof goes through
   `EqvGen` saturation and `isQuotientMap_adjunctionMk`.
3. `mem_interior_range_transfer` is the existing `mem_interior_range_of_eq_of_mem_interior_range_of_isInteriorPoint`
   (𝓡 4), moved to `ℂ × ℂ` by `StandardKirbyReference.realCoordinates`. This is the same use as in
   `bidiskBall_mem_sphere_iff`.
4. `finitePair_childPoint_mem_boundary`: compare the literal child coordinates with `handleCoords ∘ finitePair ∘ childPoint`
   on the unglued region. If the image point were in the open parent bidisk, then by (2) it would be an interior point of
   the image. Invariance of domain would then make the child point interior to its own bidisk. That is impossible on the
   literal normal sphere `‖w‖ = normalRadius`. The only fact about `finitePair` used is that it is a homeomorphism; the
   literal child normal coordinate is traced through the literal cap.
5. CP1 for non-corner points (`‖z‖ < 2`) follows from (4). The corners `‖z‖ = 2` follow by closure: the boundary set is
   closed, `continuous_actualCoface` (gate), and `dense_noncorner`. Avoidance comes from `outer_not_mem_cap`.

## Not claimed

CP2 (the ambient framed signed Whitehead identification), multi-child extensions, compatibility through depth, Casson
standardness, DET, the Poincaré theorem.
