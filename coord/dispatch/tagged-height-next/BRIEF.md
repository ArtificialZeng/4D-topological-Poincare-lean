# CL-TAGGED-UPPER-DIAGONAL-CONSUMER

Root approved this exact task after source-level review of the parent-depth arithmetic, retained boundary case, and fixed finite-layer radial clearance. It is READY for delivery; a packet alone is not a running task or mathematical acceptance record.

## Concrete next consumer and exclusive scope

Proposed Claude module: `research/git_claude/shrinking/WhiteheadUpperDiagonal.lean`
plus its own receipt and handoff. Do not modify the tagged producer, original
spanning disk, Codex smoothing, DS061 enumeration, or an active author's file.

Consume the completed original capsule heights by placing the capsule through
its actual iterated parent `rotChart`, and prove that the resulting disk avoids
ALL future upper-diagonal product boxes. Then obtain a common positive RADIAL
clearance from any one future finite layer. That is the room needed for the
next outer disk-placement step in Freedman p.407. It is more than another
statement about heights on points already assumed to be hatches: the new proof
must cover the WHOLE actual retained disk, including its original boundary.

No DeepSeek geometry is proposed alongside this packet. Root's separate
smoothing-to-ActualBareProductConsumer task is independent and more direct.

## Fixed inputs already delivered

- Tagged checkpoint 1: `8814f828`; handoff 17 `3ff9870a`.
- Tagged checkpoint 2: `5c819b3b3d2cc46e6385a19fe36d5296744cec5d`.
- Handoff 18: `bb86d1d2de0f87eac7386d3327d6173a311ad94b`, actual file
  `coord/handoffs/CLAUDE-HANDOFF-20261019-TAGGED-HEIGHT-SUBINDUCTION-18.md`.
- Exact producer: `exists_tagged_subinduction` in `WhiteheadTaggedRelevel.lean`.
  SHA256 `884375bb05c4eb9aeb247ac1ca70e43859927550a068ac63be4da113cc9d3227`.
- Its import: `WhiteheadRotatedRelevel` at `8cf2cb04`, refining `deb52808`.
- Actual rotated descendant geometry: `e6900cf9`; local relative pair isotopy
  `43f5ffd5`. Root decision `1ab195bc` permits this new chosen defining sequence.

Author receipt 18 records official Lean 4.35, exit 0, no warnings, 20 queries
on exactly propext/Classical.choice/Quot.sound. Reuse its objects; no new routine
review or full rebuild is needed to begin the present module.

## Exact definitions and indexing

The compiled `TypeSmoke.lean` is the complete proposed contract. Its definitions
are specifications, not proofs. Production namespace can remain
`Poincare4D.BingShrinking.Whitehead`; the smoke uses `UpperDiagonalDraft` only to
avoid reserving names in an author's module.

- `spatialParent n = rotChart^[n]` on the original Angle × Complex coordinates.
- `parentLift n` applies that function to `(x.1,x.2.2)` and retains `x.2.1`.
- `upperBox e = {x | (x.1,x.2.2) ∈ rotStage e.length ∧ x.2.1 ∈ closedGap e}`.
- `futureUpperBoxes v` is the union over all `e` with `v.length < e.length`.
- `placedDisk v θ = parentLift v.length '' (heightLift θ '' truncDisk 2)`.
- `radialThickening e r` keeps the SAME spatial stage, and allows a height
  distance less than `r` from some point of the SAME `closedGap e`.

A word of length m labels an (m+1)-st middle third. Its DIAGONAL box would use
spatial stage m+1; its UPPER-DIAGONAL box uses the parent stage m. Do not swap
these. The placed original gap-v disk uses |v| parent maps.

## Checkpoint 1 — exact parent transport and whole-disk geometry

Prove the five clauses named `Checkpoint1`, as named reusable theorems:

1. `InjOn (spatialParent n) stageT`.
2. `rotStage (n+m) = spatialParent n '' rotStage m`.
3. For ORIGINAL x ∈ stageT,
   `spatialParent n x ∈ rotStage (n+m) ↔ x ∈ rotStage m`.
4. If p ∈ ORIGINAL `truncDisk 2` and `spanMap p ∈ rotStage(q+1)`, then
   p lies on `truncEdge 2`, or p = `hatchHomeo h z` with ‖z‖≤2.
   Keep this boundary alternative. Do not assume that every such point is
   already in a hatch, and do not replace the retained disk by the hatches.
5. `IsCompact (upperBox e)` for every original finite word.

Direct available producers:
`injOn_rotChart`, `rotStage_one`, `rotStage_subset_stageT`,
`norm_spanMap_snd_le`, `truncDisk_inter_preimage`, `hatchHomeo` and the actual
hatch parameterizations. The source `truncDisk_inter_preimage` is in
`WhiteheadSpanningDiskCollarTrunc.lean:914`; no collar reconstruction is needed.
For continuity of iterates use the actual source restriction of tubeChart;
rotChart is not being assumed a globally continuous homeomorphism on all C.

Commit this checkpoint and continue checkpoint 2 without waiting for review.

## Checkpoint 2 — future-box avoidance and actual finite-layer clearance

Prove `FutureBoxConsumer` in the smoke, then the full `Checkpoint2` terminal.
Suggested theorem names: `placedDisk_disjoint_futureUpperBoxes` and
`exists_tagged_upper_diagonal_clearance`.

The terminal retains VERBATIM all conclusions of the existing producer in
`TaggedOutput`, then adds compactness of each actual placed image, avoidance of
the whole future union, and:

    ∀ m, |v| < m → ∃ r > 0,
      ∀ t e, e.length = m →
        Disjoint (placedDisk v (θ t)) (radialThickening e r).

This r is common to the finite tags and all 2^m gaps at that level; it is not a
claim of a uniform margin against the infinite future union.

The essential index calculation is not optional: if m=|e|>|v|=k and an actual
placed disk point is in spatial stage m, remove k injective parent maps. The
local point is in stage j+1 with j=m-k-1. The EXISTING strengthened tagged
conclusion allows `e.length ≤ k+j+1 = m`, exactly what the upper box needs.
On the boundary use `θ=L=gapCentre v` and the existing disjoint closed gaps
for unequal words. On hatch points use the actual all-depth producer.
Compactness and the finitely many words at the chosen level supply positive
radial clearance; the proof must derive it, not assume clearance/disjointness.

## Mathematical source and exact limits

Read only Freedman 1982 printed pp.406–409, local
`research/sources/freedman1982.txt:2085–2228`. Upper boxes are defined at
pp.406–407; property (1) and the positive-r room for the next stage are on p.407.
The tagged sub-induction is pp.408–409. This task realizes the future-J
avoidance part for the already approved chosen rotated elementary prototype.

It does NOT identify the prototype with every signed/ramified Casson design,
prove original arbitrary branch data coherent, prove all placed disks belong
to the final A ⊂ radial[0,1], or prove full outer induction. In particular,
current hypotheses allow arbitrary positive perturbation budgets: a separate
radial range/parent-surviving-interval argument is needed for membership in A.
These are explicit remaining tasks, not inputs to be silently added here.

Different tags in the same capsule are NOT physically disjoint: all agree off
the hatch interiors and along the boundary. Do not attempt to deduce that
false assertion from joint limiting HEIGHT injection. The present clearance
prepares later spatial/radial segregation, and is not itself property (2).

No infinite ambient conjugacy to the fixed unrotated tower is requested. The
local pair isotopy remains continuous, not smooth. No claims of Casson
standardness, DET, smoothing, or the Poincare theorem follow from this packet.

## Build and delivery

Draft smoke (read-only producer banks, writes only this packet's objects):

    python3 /Users/zeng/Lean4D-worktrees/integration/coord/dispatch/tagged-height-next/compile.py

Author actual production command, already proven in receipt18:

    bash /Users/zeng/Lean4D-worktrees/claude/research/git_claude/shrinking/whitehead-spanning-disk-build/leancheck-combined-path.sh /Users/zeng/Lean4D-worktrees/claude/research/git_claude/shrinking/WhiteheadUpperDiagonal.lean

Use official4.35 and existing banks. Record source commit, actual new compile,
terminal axiom queries standard3, exact retained boundary/range limitations.
No sorry/admit/newaxiom, no whole closure rebuild, no broad project reread.
