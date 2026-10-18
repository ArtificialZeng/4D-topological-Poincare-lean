# Independent review: actual co-core three-ball and complete boundary

FINAL PASS. Reviewer root; author cell_stretching. The entire final CocoreBall.lean and all 33 public declarations were read. No author, canonical, or reference source was changed.

## Mathematical findings

The source domain is exactly Icc[-3,3] times the full complex closed normal disk of radius1/8. The real coordinate map records height, real normal part and imaginary normal part in genuine Euclidean three-space; an actual linear map with the same function establishes convexity of the image. Compactness, boundedness and nonempty interior are proved from the real product. In particular zero is proved to lie in the product interior; these properties are not postulated.

The existing Mathlib gauge-rescaling theorem is used with those established premises to obtain an ambient homeomorphism that transports the entire interior, closure and frontier. Choosing that proved homeomorphism is ordinary Classical.choice, not an axiom asserting the desired ball recognition. Restricting the actual coordinate and ambient homeomorphisms gives Cocore homeomorphic to the full Euclidean closed three-ball.

The boundary equivalence uses the full frontier-of-product formula, the two interval endpoints and the actual complex circle boundary. It yields exactly height=-3 or height=3 or normal norm=r, including all corners. The same chosen homeomorphism sends this entire predicate to the whole two-sphere, in both directions, with an inverse parameterization formula.

The complete tubeCutDisk boundary assertion follows from its existing actual normal formula r times Circle.exp, which has norm r for every allowed transverse disk parameter. It does not use only the zero section or infer a boundary location from a generic embedding.

No defect or repair request was found. This is an intrinsic three-ball identification with an exact whole-source boundary predicate. It does not identify the co-core's ambient embedding with standard feet, prove local flatness in the ambient S3, recognize the three-piece joining union as a ball, establish standard Kirby position or zero framing, or prove Casson standardness.

## Fresh independent evidence

Run `python3 research/cocore_ball_peer_review/verify.py`. Official Lean4.35.0 (commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc) freshly compiles the whole source into this review's objects directory. The source log is empty, and the subsequent independent scan queries all33 declarations through that fresh object. All queries pass without warnings, with only propext, Classical.choice and Quot.sound. No forbidden tokens or unresolved imports were found.

The actual import-header closure has4990 sources; all5028 recorded source/configuration/provenance hashes remain unchanged. The final source hash d64431a027117d668b599463e757de6ad6aa08843d94a5c762ed66eed671548e matches the author's freeze. The complete reading is recorded in semantic-read-hashes.json; commands, environment, queries, declarations, complete logs and hashes are retained under evidence/.
