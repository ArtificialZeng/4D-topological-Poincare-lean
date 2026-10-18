# Independent review: actual arbitrary-finite block decomposition

**FINAL PASS.** Official Lean 4.35.0, independent session **90022**, exit 0.
All six frozen complete sources compile with empty diagnostics. Native enumeration
finds **107 compiled declarations**, including private and generated declarations,
and **65 public declarations**. Every transitive axiom set is contained in
`{propext, Classical.choice, Quot.sound}`. No source correction is requested.

This is a non-author semantic and mechanical review of these six targets. The
reviewer authored the separate `ArbitraryRadiusMarkedPair.lean` prerequisite;
that prerequisite is reused from **root's independent review**, not counted as a
new non-author target here.

## Frozen source scope

The full six sources, including all private proofs, were read. Frozen bytes match
`../decomposition-source-freeze.json` and the author's successful checkpoint.

| Module | Lines | Compiled | Public | SHA-256 |
| --- | ---: | ---: | ---: | --- |
| `FiniteMarkedPairBase` | 91 | 16 | 11 | `6fb257c42047ca72169b633c572c8324fd4d00234d30e0392eda8225beefc242` |
| `LocalizedKinkBlocks` | 210 | 27 | 19 | `d35a8629da900ccdc3dee4976746ded351484e6a26bcbe22c020e073d6a03802` |
| `LocalizedParentEmbedding` | 197 | 16 | 9 | `d27dace802308817cd4160a2548a172465b162e08de352e52e2be66d1f8985f2` |
| `ParentBlockDecomposition` | 139 | 16 | 10 | `c57c2e6663db1d769200c99efcf8dde485ec81c456eba6ba5e3dbabfb524be27` |
| `LocalizedFilledBlocks` | 193 | 22 | 11 | `0e39bb4e87eaca4a53c82284ea8ea651856319948033b4e95336243e3368ac24` |
| `FilledBlockDecomposition` | 182 | 10 | 5 | `134b411889068ebc806572583c9df5f322db6d97d8d0dc9e17fa4432bfd2eef6` |

The exact public and complete inventories are `public-declarations.json` and
`compiled-declarations.json`. The actual author script is
`../verify_decomposition.py`; the author result is
`../decomposition-author-evidence/verification.json`.

## Mathematical checks

1. **Actual objects and base cases.** `FiniteMarkedPairBase` uses the literal
   `CoreFramedTubeBridge.CorrectedNext sign (fun _ => 0) (fun _ => Fin.elim0)`
   adjunction as `Filled sign`. The zero-generator inclusion is surjective by
   quotient induction because the child sigma type is empty, and its inverse
   homeomorphism is genuinely constructed. The zero and one marked-pair results
   consume the existing actual zero-parent coordinates and accepted one-kink
   marked pair. They do not assert the arbitrary-generator marked pair.

2. **Entire geometric blocks, rims included.** `LocalizedKinkBlocks` constructs
   an actual whole-plane radial homeomorphism, fixed on norm at most `3/2`.
   Its norm formula outside that disk gives the exact equivalence
   `‖smallRadial z‖ ≤ 7/4 ↔ ‖z‖ ≤ 3`; on norm `3` it is multiplication by
   `7/12`. The same finite generator translations are used. Closed block disks
   of radius `7/4` are disjoint because distinct centers are at least `4` apart.
   Membership in each original hole is preserved in both directions; every
   translated block avoids all other holes and lies in the finite outside base.
   The complete corridor and every port are in the fixed region. The entire
   closed normal disk is retained unchanged by `blockOutside`, including its rim.

3. **First quotient: no omitted collisions.** In `LocalizedParentEmbedding`,
   port coherence is proved from the old actual port formula before taking
   `Quot.lift`. Injectivity covers local/local, both mixed directions, and
   outside/outside representatives. The mixed reflection theorem recovers the
   same port and source point using the actual adjunction collision theorem.
   The proof of pairwise disjoint blocks includes their ports and boundaries.
   Closed embedding follows from proved injectivity, continuity, compact source,
   and the actual Hausdorff target. `block_common` covers the whole old common
   quotient; `block_tube` (line 188) then gives the full original
   circle × closed-normal-disk formula at the finite generator's actual radius.

4. **Host and exact parent coverage.** `hostSet` is the actual finite outside
   with the open radius-`7/4` block disks removed, and is closed and compact.
   `blockOutside_range_iff` (line 38) proves the full closed-disk inverse test,
   including holes and the entire normal factor. `outside_mem_block_iff`
   checks that this test survives all quotient representatives. The actual
   quotient is covered by host plus blocks (`host_blocks_cover`, line 96):
   local representatives belong to their block; an outside representative
   either lies in the host or has distance less than `7/4` to some center.
   The exact overlap radius is `7/4`. The whole original raw outer torus lies
   in the host, rather than only its core circle or a zero-normal slice.

5. **Second quotient and the actual radii.** `LocalizedFilledBlocks` uses
   `ExplicitFiniteGeneratorTubes.radius sign k` separately for each block.
   It does not identify these radii with the one-generator chosen radius.
   Its child coordinates are the actual zero-child homeomorphism; the trace
   coordinates are the actual full torus homeomorphism. The corrected-child
   coherence is proved before the quotient map is defined. Mixed collision
   reflection recovers the same generator from the sigma label, the same child
   trace from the child homeomorphism, and the same parent trace by block
   injectivity. Quotient induction covers all remaining cases. Compactness
   needed by `isClosedEmbedding_filledBlock` is obtained from the accepted
   arbitrary-radius marked-pair homeomorphism. The whole filled quotient is
   covered, including every child point (`filledHost_blocks_cover`, line 172).

6. **Complete final collision classification, with raw marking kept raw.**
   `FilledBlockDecomposition` proves pairwise disjointness of the entire filled
   blocks in the original second adjunction. `hostIn_ne_common` excludes every
   local common patch and every outside-corridor point, with all normal
   parameters; `hostIn_ne_tube` therefore excludes the complete actual tube.
   A parent/host collision forces the original single outside radius to equal
   `3`, using the proved radial norm formula, so it lies on the complete raw
   outer solid torus. Its terminal statement (line 157) is exactly

   ```lean
   parentIn sign (hostIn sign p) = filledBlock sign k x ↔
     ∃ a : OuterTorus, x = localOuterIn sign k a ∧
       p.val = blockOutside k (outerMarkOutside a)
   ```

   The child case is ruled out by the host/whole-tube disjointness theorem;
   there is no unclassified child disk, port rim, or inner plumbing interface.
   `localOuterIn` uses **raw** `GlobalSelfPlumbing.outerMark`. These six sources
   do not replace it by `correctedMark`. The only zero-correction simplification
   is in the actual zero-generator child, where it is justified. A subsequent
   global marked-pair construction must still apply the correction and normal
   phase formulas explicitly.

No decomposition, quotient coverage, collision classification, or standard-pair
conclusion is supplied as a hypothesis. The main data are `n`, `sign`, actual
points, and membership/equality hypotheses used by the relevant classification
statements. The empty-generator case is covered without an extra nonemptiness
assumption. No hidden geometric-existence input was found.

## Independent compilation and provenance

`verify.py` began with a previously absent `objects/` directory and compiled the
six complete frozen sources in dependency order. Its exact search path is in
`environment.json`:

1. this review's fresh `objects/`;
2. `../arbitrary-radius-root-review/objects/`;
3. `casson_finite_standard_pair_peer_review/evidence-independent-fresh4-r3/objects/`.

Neither shared development objects nor the author's decomposition objects are
on that path. The prerequisite loader verifies that none of the six target
modules occurs in either reused prerequisite prefix. The final native loader
verifies each target resolves to this review's fresh object, and that its set of
modules is exactly the prerequisite set plus these six targets.

The final loader has **6,840 modules: 6 fresh targets and 6,834 reused modules**.
The reused finite-pair overlay carries its accepted prior-closure provenance in
`accepted-closures.json` and `cache-reuse.json`; pinned Mathlib/reference and
previously accepted research objects are reused read-only, not rebuilt or
newly independently reviewed in this gate. In particular, an inherited pinned
reference cache is not relabeled as a new independent source review.

`readonly-prior-loader.json` records the selected and resolved physical paths and
hash of every reused main object. `hashes-before.json` and `hashes-after.json`
freeze **18,265** selected source/control/object/available-sidecar files; all
match before/after. Recorded namespace-overlay symlink targets also match.
The root-reviewed radius helper is selected at the root-review path, and its
source/freeze/result are among the controls. This does not rebuild the old
closure or claim a fresh check of every artifact in the project.

The two large loader/audit logs contain intentional native inventory output;
they are not source diagnostic logs. All six source logs are empty. Native
`collectAxioms` was applied to every one of the 107 target declarations, not
only to a handwritten public list.

Primary machine evidence: `verification.json`, `runs.json`,
`actual-loader.json`, the declaration inventories, the before/after snapshots,
and `REVIEW_FREEZE.json`. All writes were confined to this review directory.
No author source, author freeze, old cache, canonical/reference source, or live
global-consumer file was modified.

## Exact accepted range

Accepted: actual arbitrary-finite parent and filled-block closed embeddings,
whole-quotient coverage, disjoint filled blocks, complete-tube preservation,
and the exact full raw host/block interface classification. The zero/one
marked-pair base cases are also genuine consumers of accepted prerequisites.

This batch alone does **not** finish the arbitrary-finite corrected marked pair,
infinite Casson-design realization, disk embedding theorem, proper product, or
the original four-dimensional Poincaré theorem. In particular the separately
developed global phase/corrected gluing consumer is outside this six-source
review. No local-flatness or framing conclusion has been added to the source
statements.
