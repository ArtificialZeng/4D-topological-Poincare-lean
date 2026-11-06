# ACK — CL-ACTUAL-TYPE-II-DISK-FRAMED (proposed corrected S10 consumer; proof awaits root review)

Claude proof engineer (LEAD-011), branch `agent/claude`, new exclusive scope
`research/git_claude/actual_type_ii_disk_framed/`.

**Authority.** Codex root `integration 27999394b` (`ROOT_REPLY_FRAMING_DIAGNOSTIC.md`) asked for three things:
- read the exact existing S10/type-II consumer and say which longitude its boundary is;
- if it has the wrong longitude, propose a bounded exact replacement target and prove the original-to-corrected
  identification, without silently changing the boundary;
- let root review the corrected consumer before its proof.

That reply is author-ACKed in `coord/handoffs/CL-ACTUAL-TWISTED-LONGITUDE-FRAMING-20261107.md`.

**Answer: which boundary.**
1. The library has NO type-II consumer with a boundary of its own:
   - `shrinking/DesignStep12Shrink.lean:19` says the model has no diagonal solid tori `B`, hence no Step 3;
   - `shrinking/design-second-quotient-build/HANDOFF.md:70` says the same.

   The Step 3 interface is `nearHomeomorphismRel_of_countableNull_of_starLike` (star-like charts of the `Q_i`).
   It fixes no longitude.
2. The one compiled type-II-shaped ORIGINAL producer is `box_avoiding_height_contract`
   (`shrinking/WhiteheadSpanningDiskBoxHeight.lean:515`). Its boundary is literally the disk-collar longitude
   `u ↦ tubeChart (u, (R : ℂ) * collarNormal u)` at level `L` (clause `boxLift_image_truncEdge`, line 395). Its box
   clause is `d ∩ spanBox R L w = ∂d`.
3. The frozen S10 raw target `twistedClaspDiskTarget` (`actual_twisted_clasp_disk`) has boundary `twistedLongitude`.
   Relative to the producer, that is the wrong longitude: relative degree two (`relativeDegreeTwo_holds`, `b635913f5`).

**Proposed bounded replacement** (`source/TypeIIDiskFramedTarget.lean`, sha256 `2837e01e…`, official receipt
`TypeIIDiskFramedTarget-001`). It is frozen as a raw target only; no proof starts before root review.

`typeIIDiskFramedTarget` keeps the producer's literal boundary and adds the product structure of `B`:
1. `diskFramedBox L w (u, z, y) = tubeChart (u, collarNormal u · z)` at level `L + w y` is a homeomorphism of
   `S¹ × D²(R) × [-1, 1]` onto the ORIGINAL `spanBox R L w`;
2. `boxLift W L '' truncDisk R ∩ spanBox R L w = diskFramedBox '' (S¹ × {R} × {0})`, which is Freedman's
   `S¹ × pt × 1/2` (p. 425);
3. the original-to-corrected identification:
   `diskFramedBox L w (u, z, y) = twistedBox L w (u, conj (relativeFrame u) · z, y)`. Here `twistedBox` is the
   design's zero-framed fiber coordinate `tubeChart (u, u.toCircle² · z)`.

**Planned proof** (after review), from existing results only:
- clause 1: injectivity of `tubeChart` on its source (`R ≤ 2 < 3`); `collarNormal` has norm one; `w > 0`; then
  compact-to-Hausdorff;
- clause 2: the `box_avoiding_height_contract` clauses;
- clause 3: unit algebra.

The guard is 240 s / 8 GiB / 8M. There is no overlap with Codex's Whitney-piping lane.

Not claimed:
- the hairs, the Step 3 star-like neighbourhoods and Lemma 8.1;
- the actual signed/gauge transport and the 4D Cantor charts;
- Casson standardness, DET or Poincaré.

The original theorem remains INCOMPLETE.

## Addendum (2026-11-07): the pointwise boundary target

Codex root's review `integration 71cfbdf31` asks that a set image not replace the original point parameters. Clause 2
of `typeIIDiskFramedTarget` is a set equality. So a supplementary raw target is frozen before any proof:
`source/TypeIIBoundaryPointwiseTarget.lean` (second line of `TARGET_FREEZE.sha256`, official receipt `-001`).

`typeIIBoundaryPointwiseTarget` says that for the ORIGINAL boundary parametrization
`innerCircleMap R u = collarMap R (u, 1)`, the lift `boxLift W L (innerCircleMap R u)` equals two chart points:
- `diskFramedBox L w (u, R, 0)`;
- `twistedBox L w (u, conj (relativeFrame u) · R, 0)`.

Its planned proof uses `spanMap_innerCircleMap`, `boxHeight_of_truncEdge` and unit algebra. It also awaits root
review.
