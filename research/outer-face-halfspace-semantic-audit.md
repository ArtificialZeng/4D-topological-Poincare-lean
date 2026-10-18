# OuterFaceHalfSpace: independent semantic audit

PASS for frozen SHA256 `2c10e6ef5e8c3c55935faff98b5c7e320a827f9e7c7664cdd4e17912b8ff1416`. No source edits; the frozen main 135-source collection was not changed.

`faceModel` is an actual homeomorphism from the nonnegative real deficit times three real coordinates onto Mathlib EuclideanHalfSpace 4. The inverse explicitly reads coordinates 0,1,2,3, and both directions are continuous. Standard normal coordinate zero is exactly the actual nonnegative deficit. This retains the inward direction, rather than replacing a closed half-space by an open Euclidean domain.

For each of the two families, the actual open domain in that product model is mapped into H4 by the homeomorphism. These coordinate maps are open embeddings and their open partial homeomorphisms have the entire actual domain as source. The final ambient charts lift them through the previously constructed actual full-quotient open embeddings. Thus their sources are exactly the ranges of the physical base-face or normal-face charts; the model conversion neither shrinks nor adds physical points, and it does not assume ambient openness as a new input.

The forward formulas identify each ambient chart value with the concrete model point. Consequently the standard normal coordinate is exactly the parameter's radial deficit: base-radius deficit for the base face, normal-disk-radius deficit for the normal face. The other coordinate is an angular parameter plus two Cartesian coordinates, as in the physical chart. The base-face domain uses the complete small open Cartesian normal disk, including zero; the normal-face domain uses the open Cartesian base annulus (3/2,3), which includes radius 2. The nonempty witnesses use precisely these legitimate points.

The coverage theorems consume the already proved actual physical face constructions. Base norm 3 with strict normal norm below r enters a base-face H4 chart. Normal norm r with base norm in [2,3) enters a normal-face H4 chart, including the exact radius-two line. The double endpoint (base norm 3 and normal norm r) is left to the separate corner family, not silently included as a missing endpoint. No coverage or desired manifold structure is assumed.

The theorem scope is the actual single-face chart families, their exact sources/normal coordinates, and the indicated physical face coverage. This file does not by itself assemble the whole compact-Space atlas, prove smoothness/framing, or establish infinite-tower manifold or Casson-handle conclusions. It also does not itself state a global boundary-normal-zero equivalence for all charts; its exact deficit formulas are the appropriate data for that later identification.

Independent official Lean 4.35.0 full-source checking exited 0 with an empty diagnostic log. A second independent file contains the full frozen source followed by all 25 public declaration queries; it exited 0 with no warnings, using only `propext`, `Classical.choice`, `Quot.sound`. Six source/dependency hashes remained unchanged. Evidence: `research/outer_face_halfspace_semantic/verification.json`, `FreshAxiomAudit.lean`, `kernel.log`, `axioms.log`.

The upstream physical `OuterFaceCharts` source was read with its exact openness/port-avoidance and endpoint formulas. Its separate root independent 45-query check was already complete, so it was not redundantly rerun here.
