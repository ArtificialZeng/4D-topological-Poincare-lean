# Independent review: FiniteTargetGeometry

**FINAL PASS.** Independent official Lean 4.35.0 session **10090**, exit 0.
The complete 195-line source, including both private lemmas, was read. The fresh
whole-source build has empty diagnostics. Native enumeration checks **all 40
compiled declarations**, including private/generated declarations; **17 are
public**. Every transitive axiom set is contained in
`{propext, Classical.choice, Quot.sound}`. No source correction is requested.

Frozen source SHA-256:
`58601bdb45f0362014c9721b9e7672481efeec74522618ce51bbe4c51b57a673`.
It matches `../FiniteTargetGeometry-source-freeze.json` and the author result.
The actual author script is `../verify_target_geometry.py`.

## Semantic review

The target is the literal `CompactHandle n`: the original radius
`FiniteKinkPorts.outerRadius n = 4 * (n + 1)` closed planar disk times the
**complete** original closed normal disk. This is not a newly assumed standard
pair or a quotient splitting certificate.

* `hostBase_mem_base` (line 17) uses the strict physical port radius and the
  center-distance formula to show that distance at least `7/4` from every block
  center excludes every actual port hole. `hostBaseCoordinates` (line 32) is an
  actual homeomorphism between the previously constructed host subtype and
  `HostBase n × closedBall 0 normalRadius`. Its inverse reconstructs membership
  from that proved hole exclusion. Both inverse equations are pointwise, with
  the existing subspace topology preserved.
* `hostTarget` preserves both actual base and normal coordinates. Its injection
  is proved by the two projections; its closed embedding uses the established
  compact host and Hausdorff target. Its range test is exactly the simultaneous
  distance-at-least-`7/4` inequalities.
* The two private lemmas prove the displacement formula and inclusion of every
  complete physical block disk in the original outer disk. The latter uses the
  actual finite index bound and actual centers `4*k`, not a disjointness or
  containment hypothesis supplied by the caller.
* `targetBlock k` (line 94) is literally
  `(u,w) ↦ (center k + (7/32) • u,w)`. Because the source base radius is `8`, its
  range is the closed radius-`7/4` disk, with every normal parameter and rim
  retained. `targetBlock_range_iff` (line 115) proves the reverse inclusion with
  the explicit inverse `(32/7) • (base - center k)`. Its injection and closed
  embedding are proved, not assumed. Pairwise disjointness follows from the
  already independently reviewed disjoint **closed** physical block disks.
* `target_host_blocks_cover` (line 150) covers the **entire** original target:
  either all block distances are at least `7/4`, or one is less than `7/4`.
  This includes the empty-generator case without an extra hypothesis.
* `target_overlap_norm` forces the source radius to equal `8` from the lower
  host bound and upper closed-block bound. `targetInnerHostPoint` uses the
  actual inner host point already constructed in the root-reviewed phase
  prerequisite. `target_interface_iff` (line 178) classifies both directions of
  every target host/block equality:

  ```lean
  hostTarget p = targetBlock k q ↔
    ∃ z : sphere (0 : Plane) (FiniteKinkPorts.outerRadius 1),
      (q.1 : Plane) = z ∧ p = targetInnerHostPoint k (z,q.2)
  ```

  No condition restricts `q.2` to zero or to the interior of its disk. The
  statement includes the complete outer solid-torus interface, including its
  normal rim. The normal coordinate is unchanged on both sides.

There is no hidden geometric existence input, no global cancellation premise,
and no use of a desired overlap or coverage conclusion as a hypothesis. No raw
marking is identified with a corrected marking in this source. This target-side
coordinate geometry is suitable for the separate corrected gluing consumer;
the latter is not a theorem of this file.

## Independent environment and exact reuse

Only this source was freshly compiled in a previously empty `objects/`.
`environment.json` records the precise search path:

1. this independent fresh target directory;
2. `../decomposition-independent/objects/` (the six-source non-author review just
   completed in session 90022);
3. `../host-phase-root-review/objects/`;
4. `../arbitrary-radius-root-review/objects/`;
5. the accepted `casson_finite_standard_pair_peer_review/` independent overlay.

The reviewer is **not** the author of `FiniteTargetGeometry`. The reviewer did
author `HostNormalPhase` and `ArbitraryRadiusMarkedPair`; both are reused from
**root's independent checks**, and are not counted as non-author fresh targets
here. The loader verifies all six decomposition modules select this reviewer's
accepted independent objects and both helpers select root's review objects.
No target object exists in those prerequisite prefixes, and the shared
development and author target directories are absent from the search path.

There are **6,842 actual loaded modules: 1 fresh target and 6,841 reused modules**.
Every final prerequisite loader path agrees with the prerequisite-only run; the
final module set is exactly the old set plus `FiniteTargetGeometry`. Available
selected object sidecars and the source/control files are frozen by **18,279**
before/after hashes, all equal. Namespace-overlay symlink targets are unchanged.
Old Mathlib/reference/research closures were reused read-only, not rebuilt or
newly independently reviewed in this one-source gate. Prior accepted overlay
provenance is inherited explicitly from the six-source report and the old
finite-pair peer evidence.

The two large inventory logs are intentional loader/native declaration output;
`whole-source.log` is empty. `collectAxioms` checks every compiled declaration,
not only the 17 handwritten public entries. Exact inventories, loader paths,
commands, hashes, and controls are in `verification.json`, `runs.json`,
`compiled-declarations.json`, `public-declarations.json`, `actual-loader.json`,
`hashes-before.json`, `hashes-after.json`, and `REVIEW_FREEZE.json`.

All writes were confined to this independent review directory. Author sources,
freezes, shared environments, accepted caches, and the root's live
`FiniteMarkedPair` global consumer were not modified.

## Scope

Accepted: actual target host identification, closed physical block embeddings,
full target coverage and exact full-normal host/block interface. The source
does not itself prove the arbitrary-finite corrected marked pair, infinite
Casson realization, proper product, or the original Poincaré theorem.
