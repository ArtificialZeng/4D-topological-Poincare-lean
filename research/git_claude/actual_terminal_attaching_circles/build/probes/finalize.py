import sys
P, S = sys.argv[1], sys.argv[2]
s = open(P + '/C.lean').read()
a = '  simp only [localPositivePiece, if_neg h]\n'
assert s.count(a) == 1
s = s.replace(a, '  simp only [localPositivePiece, ite_eq_right h]\n')
doc = '''
/-!
# CL-ACTUAL-TERMINAL-ATTACHING-CIRCLES: first-package proof

For every original `T`, `N`, terminal `v : Vertex T N` and port `k`, the literal original generator circle
`coreCircle (T.sign N v) k = tube k (·, center)`, pushed into the SAME Stage by `stageBlock`:

- **lifts to the Stage positive boundary** (`terminalCircle`). At the top level the local piece is the whole block
  positive boundary (`coreCircle_mem_top`, via the original `originalTube_mem_positive`); root's `localIn T N N v` is
  the lift;
- **is a closed embedding**: a continuous injection (an injective `stageBlock` and `injective_coreCircle`) from the
  compact `loopCircle` into a T2 space;
- **avoids the WHOLE `negativeFace T N`** (`tube_ne_rootMark`, by the actual quotient classification):
  - same level: an injective `stageBlock`, then root's `originalTube_not_negative`;
  - adjacent: `adjacent_block_equal_iff` puts the tube point in the child's `correctedMark` range, which
    `originalTube_not_negative` forbids;
  - far: `far_levels`;
- **separates ports**: same vertex via `disjoint_tubes`; different vertices via `same_level`.

No supplied circle, chart or rebuilt tube. NOT claimed: zero-time projection injectivity, boundary layers/annuli
(root's), smooth/locally-flat/Kirby structure, 4.3, CH, DET.
-/
'''
s = s.replace('import StageSpineSeam\n', 'import StageSpineSeam\n' + doc, 1)
open(S + '/source/TerminalAttachingCircles.lean', 'w').write(s)
open(P + '/C.lean', 'w').write(s)
print('ok')
