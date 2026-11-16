# B7A plan — 2026-11-16

Authority: Claude leads; this directory alone is writable. No subagents, network,
Git mutation, dependency rebuilds, or environment edits. Frozen R4DStatements is
read-only. Imports probe 002 passed (the supplied run 001 also passed).

## 1. Tree

Let Fiber d = {v : Vertex Q (d+1) // rootPortOf Q d v = a}.
Use a finite enumeration Fiber d ≃ Fin (Fintype.card (Fiber d)). The level-zero
fiber is the singleton (Q.children 0).symm a, so width_zero follows. The signs
and kink counts are Q.sign (d+1) and Q.kinkCount (d+1), pulled back along the
enumeration. Restrict Q.children (d+1): its parent lies in Fiber d by the
Nat.rec step of rootPortOf. Conversely any port of a fiber parent has a child
in Fiber (d+1). This gives children as an actual equivalence, not an axiom.
All new recursive definitions must use Nat.rec.

## 2. Topological map

Preferred construction avoids a fresh quotient descent: RootHandle tree is the
standard compact handle whose kink count is the chosen first child. Map it by
ArbitraryTree.nodeEmbedding Q 1 ((Q.children 0).symm a). Its restriction to
stageSet tree m defines into once node-block naturality is established by
induction on d. The diagram is nodeBlock tree d v followed by this map =
nodeBlock Q (d+1) (the fiber vertex) on identical signed block coordinates.

Relevant constructors found by grep:
* CorrectedStageR3: stageSet (finite union of nodeBlock ranges), blockIn,
  stageMap, compact_stageSet, rootMark.
* ActualTreeRegions: nodeEmbedding, isClosedEmbedding_nodeEmbedding,
  nodeBlock, isClosedEmbedding_nodeBlock, node_trace, node_overlap,
  region_nested, disjoint_regions.
* InfiniteCorrectedBlockRelation: adjacent_block_equal_iff.
* InfiniteCorrectedBlockQuotient: BlockUnion, homeomorph, homeomorph_block,
  homeomorph_root_outer, homeomorph_window_occurrence (fallback descent API).
* R34Carrier: stageMap_injective, stageMap_lowerSpine (same-tree truncation
  only; these are not a ready-made subtree map).

The finite union formula and the vertex equivalences prove range_eq. Ambient
nodeEmbedding injectivity proves into injective; compact source plus Hausdorff
target proves IsEmbedding (or compose subtype embeddings).

## 3. Every SubTower field

* tree: the finite-fiber LevelTree above.
* tower.nonterminal: restrict G.nonterminal to levels d+1 ≤ m+1.
* tower.calibration: G.calibration, independent of the tree.
* tower.spines: SpinesR3Assembly.finiteSpines tree m; restrict G.spines using
  BlockPin G and edge_eq, which determine the connecting maps.
* tower.smoothStage: genuinely remaining producer, not supplied by topology.
* pin: definition of the canonical blockSpine, hence no smooth hypothesis.
* into/embedding/range_eq: the ambient nodeEmbedding restriction above.
* smooth: remaining smooth compatibility for that same map and supplied atlas.
* spine_eq: needs a genuine seam-intersection argument. At j=0 this asserts
  that the preceding root core and its connecting cylinders contribute only
  points of the first child core; not implied just by range_eq. Inspect pinned
  cylinder construction and cap/outer-coordinate lemmas before asserting it.
* root_eq: node_trace and block_outer identify the child outer mark exactly
  with the parent explicitAttachMap at a. Requires the same coordinate transport
  as the map; no smooth input should be necessary.

## 4. Intended reduction and gate

If the topological spine seam assertion holds, SubTowerSmoothInput G a should
contain exactly a SmoothStage for the canonical tree and SmoothEmbedding4 of
the constructed inclusion for its charts and G.smoothStage.charts. No tree,
range, pin, or spine assertion may be hidden in that hypothesis. If a frozen
field fails, report the exact obstruction and stop rather than silently weaken
it. Probe all modules first; at most three official builds per module.
Audit owned declarations transitively for allowed axioms only and reject unsafe
recursors. Independent peer acceptance is reserved to the lead.
