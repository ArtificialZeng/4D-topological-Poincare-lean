import sys
P, S = sys.argv[1], sys.argv[2]
s = open(P + '/S.lean').read()
doc = '''
/-!
# CL-ACTUAL-SEAM-CORNER-LOCUS: proof

For EVERY original `n`, `sign` and kink `k`, the ORIGINAL explicit attaching tube `ExplicitFiniteGeneratorTubes.tube
sign k`, on its FULL CLOSED normal disk, meets concave plumbing corner tori as follows.

- **Finite transfer** (`tube_mem_corner_iff`). The tube is `actualMap ∘ coordinateLift`, and both `actualMap` and
  `oldMap` are injective (`coordinateLift_spec`, `oldMap_local`, `actualMap_local`). A meeting with kink `j`'s corner
  therefore forces `j = k` (Σ-index), and is equivalent to the protected single-kink tube meeting its own corner. So
  every other corner is excluded.
- **Single-kink locus** (`family_corner_iff`). With `ExplicitProtectedTube.tube_apply`, the tube point is
  `periodicFamily (z, (Re w, Im w))`.
  - First half `z = t/2` (`periodicFamily_first_half`, every transverse `q`): the point is `localInclusion
    (localPoint t q)`, and `closedRealization (localPoint t q) = polarMap (localCoordinates …)`. The ambient norms are
    `firstRadius σ`/`secondRadius σ`, both equal to `normalRadius` iff `σ = 0` (`polar_corner_iff`).
  - Second half `z = (1+t)/2` (`periodicFamily_second_half`): the point is an outside point. It equals a local point
    only at a port (`adjunction_cell_eq_lower_iff`), and port points have a coordinate of norm `portRadius`
    (`port_not_corner`).
  - The port faces `z = 0` and `z = 1/2` are first-half points with `σ = ±gap`.

This is a corner LOCUS only: NOT piecewise smoothness, NOT framing, and no sign-specific counts. NOT claimed: 4.3,
CH, DET.
-/
'''
s = s.replace('import SeamCornerLocusTarget\n', 'import SeamCornerLocusTarget\n' + doc, 1)
s = s.rstrip() + '\n'
open(S + '/source/SeamCornerLocus.lean', 'w').write(s)
open(P + '/S.lean', 'w').write(s)
print('ok')
