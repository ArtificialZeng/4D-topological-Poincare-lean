# Proposed infinite branching space: exact retained-set semantics

The finite inputs are the actual `FiniteBranchingPlumbingTower.Stage T d`, its literal ordinary-adjunction step, and the already derived recursive physical boundary. `LevelTree` is only finite combinatorial incidence/count/sign data. The infinite construction must not add atlas, framing, engulfing, or standardness fields.

Define `OpenStage T d` as the complement of the **entire next attaching trace** `range (markedAttachingMap T d)` inside `Stage T d`. This is an actual open subset because the attaching domain is compact and the stage is Hausdorff. It is not the stage interior and does not delete the rest of its boundary.

The previous actual geometric theorem `disjoint_next_attachment_previous_stage` puts **every point of the complete compact stage d** into `OpenStage (d+1)` after applying its genuine step map. In particular, each currently omitted attaching point is represented one stage later. The off-trace quotient parent map makes the restricted open-stage successor map an actual open embedding. Its sequential quotient defines the topology of `Limit T`.

Required preservation tests:

- Complete stage maps into the limit must be continuous closed embeddings, commute with every actual step, have nested images, and exhaust the entire limit. Leaves that drop out of the frontier remain points of the complete stage and are consequently retained.
- The limit topology must be the final topology of these **complete** stage maps, not just an arbitrarily selected interior union.
- Define the literal limit boundary as the union of images of `OpenStage d` intersected with the finite physical boundary. On open-stage maps the finite boundary is preserved exactly.
- For a complete stage, the correct boundary inverse image is **`keptStage d (physicalBoundary d)`**, not the full old boundary. The strict-normal interior of this stage's next attaching marking becomes interior after the next attachment; the attaching edge is retained. This is intended gluing behavior, not a missing boundary representative.
- The entire original root outer marking is disjoint from all next attaching tubes already in stage zero, remains represented in the complete-stage exhaustion, and must remain on the limit boundary. It must not disappear by taking stage interiors.
- Empty successor levels give actual homeomorphic constant stages, not definitionally identical quotient types. No positivity assumptions on branching are needed for this topology; a later Casson-handle statement must separately specify any necessary nontermination condition.

Reference implementations read: canonical `InfiniteLinearTower.lean` (actual open stages and complete-stage inclusions), `InfiniteLinearFinalTopology.lean` (final topology), `InfiniteTowerBoundary.lean` (full inclusion preimages), and `InfiniteTowerInterior.lean` (interior as a subsequent boundary-complement construction). Their linear scope is not itself a proof for branching. New branching proofs must instantiate the real full-Sigma attaching maps and the proved branching geometry.

At the time of this audit, this is the exact construction and proof checklist, not a claim that an infinite Casson handle is standard or that the original benchmark has been completed. The accompanying new source files will record which obligations are actually checked.
