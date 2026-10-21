# Receipt MC2 — CL-ACTUAL-MULTICHILD-FRAMED CP2: the simultaneous gluing of the one-child ψ over all children

- Root dispatch `7ae03052c`, CP2. Builds on:
  - CP0 (`b09f57235`, the exact statement) and CP1 (`03d523586`, the interface and the radius supply);
  - the one-child ψ of CL-ACTUAL-BOUNDARY-PSI, `exists_actual_boundary_psi_gauge` (receipt 103);
  - the receipt-99 quotient gluing (`exists_glue`, `glue_injective`).
- Read-only library consumers:
  - covers: `filledHost_blocks_cover`, `target_host_blocks_cover`;
  - interfaces: `source_mixed_iff`, `mapped_mixed_iff`, `target_interface_iff`;
  - disjointness and injectivity: `disjoint_targetBlocks`, `mappedBlock_range`, `injective_mappedBlock`,
    `injective_targetBlock`;
  - local pair: `localPair_outer_raw`, `localPair_boundary_preimage`;
  - outer torus: `finitePair_host`, `finitePair_outer`, `outerIn_host`;
  - invariance of domain: `homeomorph_mem_bidiskBoundary_iff`, `SingleKinkCancellation.cancellation`.
- Source: `research/git_claude/multichild_framed/ActualMultiChildGluing.lean`, 476 lines, sha256
  `f5bb34b5aed7010d246fb44aa7589a5c1244db29eb69284adbb6793304e8b00b`.
- Official Lean 4.35.0 via `compile-mc.sh`: exit 0, empty log (`build/compile-MC2-Gluing.txt`).
- Owned audit (`build/AuditMC2.lean.txt`): `AUDIT-MC2 owned declarations=67 nonstandard=0` (`build/audit-MC2.txt`).
  Terminal `#print axioms` gives `[propext, Classical.choice, Quot.sound]` for:
  - `localPair_mem_boundary_iff`, `blockPsi_outer`;
  - `compat`, `sep`, `surjective_Gval`;
  - `multiChildFramed_of_localPsi`, `multiChildFramed_of_psi`, `framedFace_of_multiChild_one`;
  - `multiChildFramed_of_product`, `correctedMultiChild_of_product`.
- Controls (`build/ControlMC2.lean.txt`, `build/control-MC2.txt`; exit 1). All three fail semantically:
  1. The comparison is claimed WITHOUT the one-child ψ data, hence without the window product. The gluing needs it.
  2. The comparison is claimed in the WRONG normal gauge `rN = !sign`. The glued map realizes `rN = sign`.
  3. The identity of the parent boundary is claimed to realize the comparison. It does not send the cofaces to
     their targets.

## The main statement (exact)

```lean
theorem multiChildFramed_of_product (sign : Fin n → Bool)
    (hΦ : ∀ k, ActualBoundaryPsi.TargetWindowProduct.FullProductExists (sign k)) :
    MultiChildFramedStatement sign (fun _ => true) sign
```

This is CP0's statement. It unfolds to: there is ONE `H : BoundarySphere n ≃ₜ BoundarySphere n` such that
- `H (parentOuterN p) = parentOuterN p` for EVERY point `p` of the whole parent torus `OuterTorus n`;
- for every child `k` and every `a`, `H` sends `multiCoface sign k a = cap sign k 0 (cofaceParam 0 a)` to
  `targetBlock k (phaseDisk (innerPhaseExtension sign k) (target (sign k) true (sign k) a))`.

Each child keeps its original index `k`, its sign `sign k`, its block `targetBlock k`, its block phase
`innerPhaseExtension sign k` and the gauge `rL = true`, `rN = sign k` of CL-ACTUAL-BOUNDARY-PSI. There is no
arbitrary tube placement and no certificate standing in for the conclusion.

## Proved

- `localPair_mem_boundary_iff`: the local pair preserves the boundary. This is invariance of domain through the
  library cancellation.
- `LocalPsi s`: the one-child ψ together with its parent and coface equations. `nonempty_localPsi s hΦ` supplies it
  from `exists_actual_boundary_psi_gauge`.
- `blockPsi k`: ψ at the sign of child `k`, transported to block `k` by CP1's `blockTransport`. Its laws:
  - `blockPsi_outer` (**the seam**): on the COMPLETE local torus, `blockPsi` is exactly the local pair. This follows
    from the corrected marking and `localPair_outer_raw`;
  - `blockPsi_onTorus`: if the value lies on the parent sphere, the point lies on the local torus;
  - `blockPsi_normal` and `blockPsi_coface`.
- The pieces `HostB ⊕ Σ k, BlockB k`:
  - the actual position `Epos` is given by `mappedHost` / `mappedBlock`;
  - the value `Gval` is the identity on the host and `targetBlock k ∘ phaseDisk ∘ blockPsi k` on block `k`.

  Their laws:
  - `surjective_Epos`;
  - `compat`, the seams. Host and block meet only on the complete torus, where both sides agree, and distinct blocks
    are disjoint;
  - `sep`, the separation, by `target_interface_iff` and `disjoint_targetBlocks`;
  - `surjective_Gval`.
- `localCoface_mem_BlockB` and `multiCoface_mem_boundary`. These do not use ψ: a coface is not a torus point, by
  `sourceOuter_ne_sourceCoface`.
- `multiChildFramed_of_localPsi`: the quotient gluing gives `H`. `multiChildFramed_of_psi` uses the SAME ψ for every
  child of the same sign.
- `framedFace_of_multiChild_one` is the consistency check. At `n = 1` the gluing gives back the one-child
  `FramedFaceStatement (actualCoface s) (target s true s)` of CL-ACTUAL-BOUNDARY-PSI, through CP0's
  `multiChild_one_iff`.
- `multiChildFramed_of_product` and `correctedMultiChild_of_product` are the conditional forms on
  `FullProductExists`.

## Status

The result is **conditional**. Its only hypothesis is the one-child ψ at each child sign, which exists under Codex's
`FullProductExists` at that sign. That product is OPEN, and Codex owns it.

The localization route needs no `n`-window product: only the `n = 1` window product at the signs that occur.

## Not claimed

None of the following is claimed:
- `FullProductExists`, and so any unconditional one-child or multi-child statement;
- depth coherence, the τ-labelled six-stage control, radial coherence, or Thm 5.1 control;
- Casson standardness, DET, HC or Poincaré.
