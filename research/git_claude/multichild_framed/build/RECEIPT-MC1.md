# Receipt MC1 — CL-ACTUAL-MULTICHILD-FRAMED CP1: the actual block interface and the radius supply

- Root dispatch `7ae03052c`, CP1. Builds on CP0 (`b09f57235`). Read-only library consumers:
  - `LocalizedFilledBlocks` (`filledBlock`, `filledChild`);
  - `ParentBlockDecomposition`;
  - `FiniteMarkedPair` (`source_mixed_iff`, `projection_same_fibres`, `mappedBlock`);
  - `FiniteTargetGeometry` (`targetBlock_radius`);
  - `GeneratorRadiusChange` (`filledHomeomorph` and its laws);
  - `homeomorph_mem_bidiskBoundary_iff`.

  Read-only Codex consumers: `normalizedCoface`, `normalizedOuter`, `radiusBoundary`, `original_sourceCoface_eq`,
  `original_sourceOuter_eq`.
- Source: `research/git_claude/multichild_framed/ActualMultiChildInterface.lean`, 277 lines, sha256 `8f2b6ea6c1cf459f6329f00ddc3a6a315280126e9102cefe09f79bb78e253f05`.
- Official Lean 4.35.0 via `compile-mc.sh`: exit 0, empty log (`build/compile-MC1-Interface.txt`).
- Owned audit (`build/AuditMC1.lean.txt`): `AUDIT-MC1 owned declarations=30 nonstandard=0` (`build/audit-MC1.txt`).
  Terminal `#print axioms` gives `[propext, Classical.choice, Quot.sound]` for `radiusTransport_mem_boundary_iff`,
  `blockTransport_sourceOuter`, `host_block_overlap_iff`, `multiCoface_eq_block` and `block_mem_boundary_iff`.
- Controls (`build/ControlMC1.lean.txt`, `build/control-MC1.txt`; exit 1). All three fail semantically:
  1. Two distinct localized blocks are claimed to meet. They are disjoint.
  2. A block point whose local normal is strictly inside is claimed on the parent boundary. That needs the normal
     circle.
  3. The one-child parent torus is claimed to land on the UNTWISTED local marking. It lands on the corrected
     `markingTwist` marking.

## Answer to the BRIEF's interface question (proved, not assumed)

**Yes.** The overlap of the retained host with the localized filled block `k` is exactly the complete local parent
attaching torus. `host_block_overlap_iff` states it: `parentIn (hostIn p) = filledBlock k x` iff
`x = localOuterIn sign k (outerCoordinates q)` for some `q` in the WHOLE `OuterTorus 1`, with
`p = targetInnerHostPoint k q`.

## Proved

- **The radius supply** `radiusTransport` works between any two positive radii below the protected radius. It is the
  library `filledHomeomorph` to the smaller radius, then the inverse of the other. Its laws:
  - `radiusTransport_outerMark`: every `outerMark a` is fixed;
  - `radiusTransport_cell`: child normals scale by the positive real `r₂ / r₁`, with no twist;
  - `radiusTransport_normalizedCoface`: the whole coface parameter is preserved;
  - `radiusTransport_mem_boundary_iff`: the literal filled boundary is preserved.
- **`blockTransport sign k : RFs (sign k) ≃ₜ LocalFilled sign k`**, from the one-child radius to the block radius.
  These are separate `Classical.choose` values, so no equality is assumed. Its laws:
  - `blockTransport_sourceCoface`: `sourceCoface` goes to `localCoface`;
  - `blockTransport_sourceOuter`: `sourceOuter a` goes to `localOuterIn (outerCoordinates (markingTwist a))`;
  - `blockTransport_mem_boundary_iff`: the boundary is preserved.
- `filledBlocks_disjoint`; `finitePair_block` and `finitePair_block_eq` (the pair on a block is
  `targetBlock k ∘ phaseDisk (innerPhaseExtension sign k) ∘ localPair k`).
- **`multiCoface_eq_block`**: `multiCoface sign k a = finitePair sign (filledBlock sign k (localCoface sign k a))`,
  via `localChild_capCoordinates`. The cell is `(a.2/2, r_k · e^{i a.1})`.
- **`block_mem_boundary_iff`**: a block point is on the parent boundary iff its local-pair normal has norm
  `normalRadius`. Block bases stay strictly inside `outerRadius n` (`block_base_lt`).

## Not claimed

None of the following is claimed: the simultaneous gluing (CP2), any `n ≥ 2` framed comparison, depth coherence,
Thm 5.1 control, or Casson standardness. `FullProductExists` remains OPEN (Codex).
