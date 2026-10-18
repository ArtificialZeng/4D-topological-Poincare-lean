# Independent review: the actual global attaching-height homeomorphism

FINAL PASS. Reviewer root; author geometry_replacement. The complete final CocoreAttachmentHeight.lean and all 17 public declarations were read. No author, canonical or reference source was edited.

The height is literally F(u)=(7/16)cos(u/2)-u/4, the existing actual tubeCutDisk height. The derivative is proved to be -(7/32)sin(u/2)-1/4. The global sine lower bound yields F'(u)≤-1/32<0, hence strict antitonicity on all of the real line. This does not rely on a small transverse parameter restriction.

The cosine bounds prove that F(u)+u/4 stays between -7/16 and 7/16. From those explicit inequalities the two end limits are established. More directly, for any desired y the values at -4y+4 and -4y-4 bracket y. Continuity and the intermediate value theorem therefore prove actual surjectivity. Strict antitonicity and surjectivity construct a real-line homeomorphism through the order dual. No bijection or inverse-continuity hypothesis is added.

The final formulas compare with the original complete tubeCutDisk, using its exact established height expression, and recover the original real transverse coordinate via the inverse. Both plumbing signs and every parameter of the actual closed normal disk are retained.

No defect or repair request was found. The result supplies one actual global coordinate and its inverse. It does not supply a whole two-dimensional boundary disk chart, local flatness, a standard pair, zero framing, or Casson standardness.

## Fresh verification

Official Lean 4.35.0 (commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc) freshly compiled the complete final source into this review's own objects directory with empty diagnostics. All 17 public declarations were independently scanned and queried through that fresh object; no warnings and only propext, Classical.choice and Quot.sound were reported. Forbidden tokens and unresolved imports are absent.

The actual import-header closure contains 4,989 sources. All 5,027 tracked source/configuration/provenance hashes stayed unchanged. The final source hash 357daed23bae2654031b0a445bc482ce43f3888abc4b8d64973ba2e46df540b3 matches the author freeze. The full-source read is recorded in semantic-read-hashes.json, and all exact commands, queries, environment, diagnostics and hashes are retained under evidence/. Reproduce with `python3 research/cocore_attachment_chart_peer_review/verify.py`.
