# Actual arbitrary-finite decomposition — author checkpoint

The six sources in `decomposition-source-freeze.json` are frozen. They do not assert the final arbitrary-n marked-pair theorem. They construct its actual source-side geometry for every finite n and every sign function, using the original `CorrectedNext sign (fun _ => 0) ...` quotient.

## Actual results

* `FiniteMarkedPairBase`: the precise target is `Filled sign ≃ₜ CompactHandle n`, preserving the original corrected outer marking on every longitude and closed normal-disk parameter. Its n=0 witness is derived from the actual empty-child quotient; its n=1 witness consumes the accepted marked-pair theorem.
* `LocalizedKinkBlocks`: an explicit radial homeomorphism sends the old radius-three disk to radius 7/4, fixes the entire radius-3/2 disk, and hence fixes the whole actual generator corridor. The block centers are the existing `4*k`. Disjointness and avoidance of every other actual plumbing hole are proved by the literal inequalities. The whole normal disk is unchanged.
* `LocalizedParentEmbedding`: each complete signed old plumbing has a closed embedding `block sign k` into the original arbitrary-n parent. The blocks are pairwise disjoint in the actual quotient. `block_common` checks every representative, including all local plumbing points. `block_tube` preserves the entire actual generator solid torus, with its actual chosen radius and complex transverse parameter.
* `ParentBlockDecomposition`: the actual host is the outside disk bundle after deleting the open block disks. It is compact and embedded; the exact block range test holds on all original outside representatives. The host and complete blocks cover the entire parent, and every host/block collision has physical radius exactly 7/4. The original entire outer torus lies in the host.
* `LocalizedFilledBlocks`: each actual restricted filled single-kink block at `ExplicitFiniteGeneratorTubes.radius sign k` embeds into the original n-generator filling. The child coordinate map is the existing actual zero-kink product homeomorphism. Coherence checks every trace parameter, not just the core circle. These filled blocks plus the actual host cover the entire filled quotient.
* `FilledBlockDecomposition`: the complete filled blocks are pairwise disjoint. The host misses the complete original common generator chart and each entire tube. The terminal `filledHost_interface` classifies every host/block collision exactly as a point of the original radius-three raw outer torus, including all normal parameters. Thus the remaining quotient descent has actual coverage and complete fibers available; these are not assumed certificates.

## Precise source-side interface

```lean
parentIn sign (hostIn sign p) = filledBlock sign k x ↔
  ∃ a : GlobalSelfPlumbing.OuterTorus,
    x = localOuterIn sign k a ∧
    p.val = blockOutside k (GlobalSelfPlumbing.outerMarkOutside a)
```

`smallRadial_outer_three` supplies the literal base formula `(7/12) • z` on radius three. With the accepted arbitrary-radius marked pair's radius-eight target, physical target coordinates are `4*k + (7/32) • z`.

The relative marking is corrected, not raw. A local pair therefore acts on the raw outer normal by exponent `if sign k then -2 else 2`. A host phase with precisely these inner exponents and the opposite of the total correction on the outer circle is necessary. Geometry's separately authored `HostNormalPhase` constructs this phase and its whole-disk inner extensions. The root owns the final `FiniteMarkedPair.lean` descent. `FiniteTargetGeometry.lean` is a later, separate producer; it is not included in this six-source freeze or gate.

## Verification and provenance

Official Lean 4.35.0: all six complete sources were compiled from an empty new object directory. Every compiled declaration, including private and generated declarations, was independently enumerated by defining module and checked with native `collectAxioms`. Only `propext`, `Classical.choice`, and `Quot.sound` occur.

Actual census: 107 compiled constants, 65 public constants; 6840 actual loaded module paths, including Init; 18263 tracked source/config/cache artifacts unchanged.

The exact independent arbitrary-radius peer object and the accepted finite marked-pair peer overlay were reused read-only. Actual loaded object paths, loader sidecars and namespace overlay targets were recorded/frozen. No Mathlib/reference rebuild or new independent review of those prior results is claimed. This is author verification of the six new sources; root independent review is separate.

Evidence: `decomposition-author-evidence/verification.json`, `compiled-declarations.json`, `public-declarations.json`, `actual-loader.json`, and before/after hashes.

This checkpoint does not prove a general Casson handle is standard, certify the Whitehead design, or prove six-to-seven reembedding/shrinkability. It does not assume branch intersections are singletons. The final arbitrary-finite pair remains the next concrete consumer until its actual quotient descent is compiled.
