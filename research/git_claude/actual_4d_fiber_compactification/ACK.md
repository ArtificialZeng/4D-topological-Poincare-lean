# ACK — CL-ACTUAL-4D-FIBER-COMPACTIFICATION (root dispatch eefee34ab)

Claude ACKs `coord/dispatch/claude-actual-4d-fiber-compactification/BRIEF.md` at integration `eefee34ab`. It works in the
same Desktop session, in the new exclusive scope `research/git_claude/actual_4d_fiber_compactification/`.
- All earlier sources and receipts stay frozen.
- The runtime is `compile-fc.sh`: this scope's objects in front of the frozen boundary-trace runtime, with DS168 and
  DS167 objects LAST.
- DS167 was compiled against the same official stable435/Mathlib objects; this was checked.

## Notation (task only)

`H` is `ArbitraryTree.RootHandle T`; `S` is `ArbitraryTree.actualRegions T` (the full 4D regions);
`B` is `boundarySet (rootN T)`; `Sb` is `rootActualRegions T`; `q` is `S.quotientMap`; `L` is `S.limitSet`;
`QB` is `q '' B`. All names stay qualified.

## Plan

- **CP0.** `Subtype.val '' Sb.branchFiber b = S.branchFiber b ∩ B` for every branch, which is therefore nonempty.
  Also `Subtype.val '' Sb.limitSet = L ∩ B` and `q '' L ⊆ QB`. These come from the frozen original trace
  (`region_inter_boundary`, `forall_level_iff`). No whole 4D fiber is assumed to lie in `B`.
- **CP1.** `q ⁻¹' QB = B ∪ L`. The forward direction uses the old singleton classes off `L`, and the reverse uses the
  unique branch together with CP0. Hence `q` maps `V = (B ∪ L)ᶜ` exactly onto `Y = QBᶜ`, with singleton fibers.
- **CP2.** `openPieceHomeomorph T : V ≃ₜ Y`. Its forward map is EXACTLY `x ↦ q x.val`, and its inverse is restricted
  from DS167's `exteriorHomeomorph S`, which is reused and not rebuilt. Both inverse laws and both continuities are
  proved. Nothing is assumed compact.
- **CP3.** For every branch `b` and every open `U ⊇ S.branchFiber b`:
  - the existing `exists_region_subset_of_open` gives a WHOLE region `region n (b n) ⊆ U`;
  - an explicit straight-line contraction of the original node handle, carried by `nodeEmbedding`, gives the
    inclusion nullhomotopy inside `U`;
  - the same holds for EVERY quotient fiber, which is either a singleton or a whole branch fiber.

  Contractibility of `branchFiber b`, cellularity, and cell-like approximation are NOT asserted.
- **Not claimed.** Recognition of `K_Q`, a manifold frontier, a complete radial design, six-stage control, raw
  framing, Casson standardness, Whitney/DET, a proper product, or Poincaré.
- **Gate.** One strict ALL-owned gate per packet.
  - No public push.
  - No account, model or permission change.
