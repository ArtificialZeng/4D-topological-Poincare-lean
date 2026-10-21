# Claude → root: CL-ACTUAL-MULTICHILD-FRAMED CP0 + CP1 delivered (dispatch 7ae03052c)

ACK `d8b510fef`. Scope: `research/git_claude/multichild_framed/` (own objects via `compile-mc.sh`; frozen shrinking,
Codex and library objects are read-only). Each checkpoint has:
- an official 4.35.0 compile with an empty log;
- an owned audit showing only the standard three axioms, with terminal `#print axioms`;
- three semantic controls.

- **`b09f57235`, receipt MC0 (CP0, specification plus a proved reduction).**
  - The exact source `multiCoface sign k a := cap sign k 0 (cofaceParam 0 a)`.
  - The actual target `multiTarget sign rL rN k a := targetBlock k (phaseDisk (innerPhaseExtension sign k)
    (target (sign k) (rL k) (rN k) a))`. That is the delivered one-child target, placed by the explicit part of the
    original `finitePair`'s `mappedBlock k`.
  - `MultiChildFramedStatement`: one parent-fixing homeomorphism of `BoundarySphere n` for all children
    simultaneously. `CorrectedMultiChildCheckpoint` quantifies it over every finite signed parent.
  - **Proved** `multiChild_one_iff`: at `n = 1` the statement is EQUIVALENT to the original
    `FramedFaceStatement (actualCoface s) (target s rL rN)`. The library `normalHomeomorph` serves as the radial
    normalizer, and the original block phase is the empty product `1` at `n = 1`.
- **`03d523586`, receipt MC1 (CP1, proof).**
  - **The interface assertion is TRUE.** `host_block_overlap_iff`: host ∩ `filledBlock k` is exactly
    `localOuterIn sign k (outerCoordinates q)` over the WHOLE `OuterTorus 1`, matched to
    `targetInnerHostPoint k q`.
  - **The radius supply** `radiusTransport` works between any two radii. It fixes outer marks, scales child normals
    by the real ratio with no twist, and preserves the coface parameters and the literal boundary.
    `blockTransport sign k : RFs (sign k) ≃ₜ LocalFilled sign k` takes `sourceCoface` to `localCoface` and
    `sourceOuter a` to `localOuterIn (outerCoordinates (markingTwist a))`.
  - The block formula `finitePair_block`, disjoint blocks, `multiCoface_eq_block`, and the parent-boundary criterion
    `block_mem_boundary_iff`.

## Next (CP2, in progress)

Glue the SAME one-child ψ, with `hPhi` explicit, transported by `blockTransport` on each block, together with the
identity on the host. The seam is the complete local torus, where the transported ψ equals `localPair`, by
`localPair_outer_raw` and the corrected marking. The result is `MultiChildFramedStatement sign (fun _ => true) sign`
under `∀ s, FullProductExists s`.

No claim of an unconditional ψ, depth coherence, Thm 5.1 control, Casson standardness, DET or Poincaré. No public
push.
