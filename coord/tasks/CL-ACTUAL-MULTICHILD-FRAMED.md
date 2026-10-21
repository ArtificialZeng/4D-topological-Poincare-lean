# CL-ACTUAL-MULTICHILD-FRAMED — simultaneous multi-child framed boundary comparison

- Status: **dispatched** by root `7ae03052c` (BRIEF `coord/dispatch/claude-actual-multichild-framed/BRIEF.md`),
  ACK `d8b510fef`. The exclusive scope is `research/git_claude/multichild_framed/`, this file and
  `coord/handoffs/CLAUDE-MULTICHILD-*.md`. The dispatch scope supersedes the proposed scope below.
  - CP0 is DELIVERED: `b09f57235`, receipt MC0. It gives the exact statement and the proved `n = 1` reduction.
  - CP1 is DELIVERED: `03d523586`, receipt MC1. The interface is the complete local torus, and it supplies the
    radius.
  - CP2 is DELIVERED CONDITIONALLY: `f74f3193d`, receipt MC2. It is the simultaneous gluing of the same one-child ψ with the
    identity host, giving `multiChildFramed_of_product`. Its only hypothesis is Codex's open `FullProductExists` at
    the child signs.
  - MC3: `baace60b6`, receipt MC3. It is the exact consumer extension. CP2 already covers the actual tree caps
    `cap sign k (childCount …)` at every node of an arbitrary `LevelTree` (`node_multiChildFramed`,
    `nodeEmbedding_child_coface`), under the same window-product condition.
  - MC4: `5d744cd4e`, receipt MC4. It is the pattern form. Each per-node `H` restricts to the coattaching solid torus rel its
    boundary torus: a `P : Parameters ≃ₜ Parameters` carrying the actual child patterns to the standard ones
    (`nodePattern_of_framed`, `tree_nodePattern`). It also gives the actual tree recursion in coface parameters
    (`nodeEmbedding_child_pattern`). This is the per-node input of a depth recursion.
- Not claimed: `FullProductExists`, depth coherence, Thm 5.1 control, Casson standardness, DET, Poincaré.

## Original proposal (2026-10-21, kept for the record)

- Owner (proposed): Claude, `agent/claude`. Proposed reviewer: Codex.
- Proposed write scope: `research/git_claude/shrinking/ActualMultiChild*.lean`, its build evidence in
  `research/git_claude/shrinking/actual-signed-coface-build/`, this file, and
  `coord/handoffs/CLAUDE-MULTICHILD-*.md`.
- Dependencies: CL-ACTUAL-BOUNDARY-PSI. It is delivered conditionally on Codex's open `FullProductExists`; see handoff
  `4ef5e931c` and receipts 97–103. It uses the existing `ArbitraryTree.cap`, `finitePair`, `baseRescale` and
  `traceRescale`.
- Real consumer: the explicit remaining gap stated in `coord/dispatch/claude-actual-signed-coface/BRIEF.md`,
  section "Real recursive consumer". After the one-parent/one-child task, "an arbitrary parent needs the
  simultaneous **multi-child** extension, with its exact index/sign assignment and one common ambient parent map
  fixing the whole parent attaching face". The same `cap` occurs at every node of `ActualTreeRegions.nodeEmbedding`.
  This is the next local input on the route to the actual `X_n` family: Freedman 1982 Thm 5.1 and footnote 8,
  printed pp. 393–395.

## Proposed bounded first checkpoint (specification, not proof)

Deliver a typechecked **contract file** with the exact multi-child target. No proof is claimed.

1. The actual sources: `multiCoface sign k a := ArbitraryTree.cap sign k 0 (cofaceParam 0 a)`, for every
   `sign : Fin n → Bool`, `k : Fin n` and `a : Parameters`. For `n = 1` this is the current `actualCoface s`.
2. The exact target placement of the `n` corrected zero-framed child tubes in the parent's `BoundarySphere n`. This
   must be derived from the actual positions of the `n` child coattaching faces under `finitePair` and `cap`, not
   chosen freely. Each child keeps `signedTubeParam₀ (xor (sign k) true)` and the gauge table computed in
   CL-ACTUAL-BOUNDARY-PSI. Only index-local constants and the explicit `baseRescale` placement are allowed. No
   longitude-dependent twist and no arbitrary reparametrization.
3. The statement `MultiChildFramedFaceStatement sign`: one homeomorphism
   `H : BoundarySphere n ≃ₜ BoundarySphere n` (or of the actual boundary) that fixes the whole parent attaching face
   pointwise (`OuterTorus n`) and sends every child coface onto its target, for all `k` simultaneously. It must
   reduce to `FramedFaceStatement` at `n = 1`. That reduction is proved in the contract file.

## Later proof checkpoints (sketch, to be fixed by the spec)

- The source: the `n`-kink plumbing boundary has an open book with `n` Hopf bands. Receipts 94–96 handle one band.
  Either generalize the open book, slab tiling and window to `n` bands, or localize: decompose the `n`-kink
  boundary into `n` single-kink pieces glued along the parent and reuse the one-child ψ. The spec phase decides
  which is genuinely available.
- The target: `n` disjoint corrected tubes in the parent boundary. Codex's window product for `n` windows would be
  needed only if the localization route fails.

## Feasibility evidence (read-only, 2026-10-21 09:3x)

- The library `Freedman/Casson/FiniteCancellation/LocalizedFilledBlocks.lean` defines
  `LocalFilled sign k := SingleKinkCancellation.RestrictedFilled (sign k) …`. That is the complete actual
  single-kink filling at the k-th generator radius `ExplicitFiniteGeneratorTubes.radius sign k`, mapped into the
  original `Filled sign`. Its companion is `ParentBlockDecomposition`.
- The one-child ψ of CL-ACTUAL-BOUNDARY-PSI fixes the WHOLE parent attaching torus pointwise. If each local
  block's interface to the parent block is that torus, a **localization route** looks available. Apply the one-child
  ψ (sign `sign k`) on each local block's exterior boundary and the identity on the parent block's exterior
  boundary, then paste along the fixed tori. This would make the multi-child comparison follow from n copies of the
  delivered one-child theorem.
- Spec questions this raises, to settle in the first checkpoint:
  1. A radius transport from `tubeRadius` to the generator radius. The analogue of Codex's
     `ActualCofaceRadiusTransport` is needed.
  2. Whether the local interface is exactly the parent outer torus.
  3. Whether the consumer needs explicit global targets. `finitePair` for `n` kinks is `Classical.choose`-based, so
     targets transported through it are opaque. Explicit targets need the explicit block coordinates.

## Not claimed

None of the following is claimed: any multi-child theorem, depth coherence, the τ-labelled six-stage control,
radial coherence, Casson standardness, DET, HC or Poincaré.
