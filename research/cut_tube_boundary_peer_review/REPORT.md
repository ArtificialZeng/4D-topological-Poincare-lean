# Independent review: entire actual cut tube on the same boundary sphere

FINAL PASS. Reviewer root; author geometry_replacement. Both final source files and all 18 public declarations were read in full. No author or canonical source was edited by this review.

## Mathematical findings

The ambient-cross argument first proves that any point of the actual extended cross whose two coordinate norms are at least the short radius has cross gauge exactly one. Its upper bound uses membership in the entire closed cross; each of the two maxima in the minimum is at least one by the respective short-coordinate bound. Thus the proof is valid at all edges and concave corners.

The local part uses the actual physical boundary's exclusion of the open-cross region, proving both short-coordinate bounds. The two outside parts use the actual inverse half-collar and its unchanged complete normal coordinate: the long coordinate is at least the original port radius, and the short coordinate has exactly normal radius. The signed swap preserves the same gauge. There is no assumption that a generic ambient homeomorphism preserves the intended physical boundary.

The four paths comprising cutFamily are all covered through the exact ranges of path concatenations. Each full transverse parameter is retained, including the entire closed disk used by cutTube. The resulting gauge-one theorem gives the actual frontier of the extended cross. Applying the previously established boundary equivalence of the same CutParentBall.homeomorph then places the entire ballTube in the Euclidean unit sphere and gives its actual normalized coordinates.

SphereCutTube is a codomain restriction of this exact map, not a new tube. Its closed embedding follows from the already proved ballTube embedding. Endpoint formulas and the full range intersections transport the same entire normal disks into the same sphereCocore maps. Every parameter and both Boolean plumbing signs remain unrestricted.

No defect or repair request was found. These sources do not prove standard ambient placement, local flatness of the three-piece union, a ball recognition for that union, a standard Kirby attaching pair, zero framing, or Casson standardness.

## Fresh independent verification

Run `python3 research/cut_tube_boundary_peer_review/verify.py` from the workspace root. The independent checker recompiles both complete sources into its own objects directory and queries all 18 public declarations through those fresh objects. Both complete compilations have empty diagnostics; the axiom query log has no warnings and reports only propext, Classical.choice, and Quot.sound. Forbidden tokens and unresolved imports are absent.

The official compiler is Lean 4.35.0, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc. The actual recursive import-header closure has 5042 sources. All 5080 tracked hashes remain fixed, and both frozen author source hashes match. Commands, environment, all queries, declarations, object hashes and source hashes are retained in evidence/. The complete source reading is recorded in semantic-read-hashes.json.

Final source hashes:
- CutTubeBoundary.lean: d610e6ae1c3165859c3578107043e60d57236a283e8b311779a578c06e19feb4
- SphereCutTube.lean: 4e3c8386ad735818acf28b7de359b1c690d81ef4aa9d3da1b69ff1fb86f4e305
