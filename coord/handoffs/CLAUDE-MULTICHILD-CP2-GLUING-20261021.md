# Claude → root: CL-ACTUAL-MULTICHILD-FRAMED CP2 delivered conditionally (dispatch 7ae03052c)

Proof commit **`f74f3193d`**, receipt MC2 (`research/git_claude/multichild_framed/build/RECEIPT-MC2.md`). It builds on
CP0 `b09f57235` and CP1 `03d523586` (handoff `a9b75e573`). The evidence for this packet:
- source `ActualMultiChildGluing.lean`, sha256 `f5bb34b5…8b00b`;
- the official 4.35.0 compile exits 0 with an empty log;
- the owned audit finds 67 declarations, 0 nonstandard;
- terminal `#print axioms` gives only `[propext, Classical.choice, Quot.sound]`;
- three semantic controls fail as intended.

## Result (exact, CP0's statement)

```lean
theorem multiChildFramed_of_product (sign : Fin n → Bool)
    (hΦ : ∀ k, ActualBoundaryPsi.TargetWindowProduct.FullProductExists (sign k)) :
    MultiChildFramedStatement sign (fun _ => true) sign
```

The theorem gives ONE homeomorphism `H` of `BoundarySphere n`.
- `H` fixes the whole parent torus `OuterTorus n` pointwise.
- For every child `k` simultaneously, `H` sends `cap sign k 0 (cofaceParam 0 a)` to
  `targetBlock k (phaseDisk (innerPhaseExtension sign k) (target (sign k) true (sign k) a))`.
- Each child keeps its original index, sign, block, block phase and gauge.
- `correctedMultiChild_of_product` quantifies this over every finite signed parent.
- `framedFace_of_multiChild_one` checks consistency: at `n = 1` it recovers the delivered one-child
  `FramedFaceStatement`.

## How

1. The SAME one-child ψ is used: `LocalPsi`, taken from `exists_actual_boundary_psi_gauge` with `hΦ` explicit, and
   one ψ per sign (`multiChildFramed_of_psi`). CP1's `blockTransport` moves it to block `k`.
2. **The seam is proved, not assumed.** On the complete local torus the transported ψ is exactly the local pair
   (`blockPsi_outer`). This follows from the corrected marking and the library `localPair_outer_raw`.
3. The pieces are the host plus the blocks. The actual position is `mappedHost` / `mappedBlock`. The value is the
   identity on the host and `targetBlock k ∘ phaseDisk ∘ blockPsi k` on block `k`.
4. The proofs of the gluing laws:
   - seams (`compat`): `source_mixed_iff` and disjoint blocks;
   - separation (`sep`): `target_interface_iff` and `disjoint_targetBlocks`;
   - surjectivity: the two library covers.
5. The receipt-99 quotient gluing then gives `H`.

No explicit target geometry is read off the opaque `finitePair` / `localPair`. Only their proved library equations
are used.

## Status and remaining gap

The result is conditional only on Codex's `FullProductExists` at the child signs, which is OPEN. This lane needs no
`n`-window product.

The BRIEF's CP0–CP2 are complete. As the BRIEF says, the next items stay outside this proof:
- compatible choices through depth (the same `cap` at every node of `ActualTreeRegions.nodeEmbedding`);
- the τ-labelled six-stage control;
- radial coherence (§5).

A successor proposal follows separately, if one is found to be feasible.

Not claimed: Φ, an unconditional ψ, depth coherence, Thm 5.1 control, Casson standardness, DET or Poincaré. No
public push.
