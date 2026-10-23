import sys
P, S = sys.argv[1], sys.argv[2]
s = open(P + '/O.lean').read()
doc = '''
/-!
# CL-ACTUAL-TERMINAL-OPEN-TUBES: proof

For every original `T`, `N`, terminal `v : Vertex T N` and port `k`, the literal open normal disk interior of the
original explicit tube, `p ↦ stageBlock T N N le_rfl v (tube k (p.1, ⟨p.2, _⟩))` (`openTube`, root's `localIn` at the
top level), satisfies:

- **Embedding**: `stageBlock`, the subtype inclusion and the canonical open boundary tube
  `interiorBoundaryTube` are all embeddings.
- **Open range** (`isOpen_range_openTube`), transported, not inferred from a closed embedding:
  - The whole terminal tube lies on no OTHER block (`terminal_tube_not_other`). The same level is ruled out by
    `same_level`; the incoming parent by `adjacent_block_equal_iff` and root's `originalTube_not_negative`; far levels
    by `far_levels`. The terminal level has no outgoing children.
  - Hence the tube lies in my open `offSeamSet`, where `stageBlock` restricts to an open embedding
    (`isOpenEmbedding_restrict`). There the retained Stage boundary is the block's own boundary
    (`offSeam_boundary_iff`).
  - The canonical open boundary tube is the trace on `boundarySet` of an open `V`. Pushing `V` through the open
    restriction gives an open Stage set, whose trace on `PositiveBoundary T N` (⊆ retained, by my
    `positiveBoundary_eq`) is exactly the tube image.
- **Whole-negative avoidance**: my `tube_ne_rootMark`.
- **Zero section**: my SAME literal `terminalCircle` (`rfl`).
- **Dependent-port disjointness**: `same_level`, an injective `stageBlock`, `disjoint_tubes`.

No supplied chart, open image, embedding, collar or separation input. NOT claimed: the positive Stage collar (root's),
smooth/Kirby/prescribed framing, Casson moves, 4.3, CH, DET.
-/
'''
s = s.replace('import Poincare4D.ExplicitFiniteTubeInterior\n', 'import Poincare4D.ExplicitFiniteTubeInterior\n' + doc, 1)
open(S + '/source/TerminalOpenTubes.lean', 'w').write(s)
open(P + '/O.lean', 'w').write(s)
print('ok')
