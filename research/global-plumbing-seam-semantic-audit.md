# Independent audit of the actual seam map

Verdict: pass for the actual continuous injective seam map and exact port
coverage. Reviewed source `formal435/Poincare4D/GlobalPlumbingSeam.lean`, SHA256
`37e1ddb29a221c23793471e4a29657e16d6ef207de5d433c81c19abc2a70839e`.
The reviewer read the entire frozen source, did not author it, and changed
no source.

The source is the actual open annulus-times-disk subset of complex
two-space with base radius between `1/4-1/32` and `1/4+1/32` and normal
radius strictly below `1/8`. On its lower closed half the map uses the
actual appropriate local tube inclusion followed by the actual global
local inclusion. On its upper closed half it uses the actual translated
outside inclusion. The numerical bounds prove membership of the latter
in the single outside base, including avoidance of the other hole and
the outer radius-three boundary.

At base norm exactly `1/4`, the two formulas are the same actual marked
port with the same base and normal coordinates. The equality is the
actual quotient coherence. Both source halves are closed and cover the
actual source, so the proved closed-piece pasting gives continuity across
the entire seam. No pre-existing chart or gluing theorem conclusion is
assumed.

Same-piece injectivity uses the actual closed embeddings and coordinate
recovery. A cross-piece equality must occur on an actual gluing port by
the adjunction collision theorem. The strict base norm bound greater
than `1/8` excludes the opposite marked port, whose corresponding
coordinate has norm at most `1/8`. The actual signed swap is explicitly
inverted on the right side. The remaining equalities recover both
source coordinates, establishing injectivity across both pieces as well.

Every actual port with strict interior normal coordinate has the actual
`portSource` representative in this annulus domain. `seamMap_port` and
`seamMap_port_outside` give exact agreement with both original marked
inclusions. This supplies the seam coverage required by the later atlas.

This module alone does not infer openness from continuity and
injectivity. The separate `GlobalPlumbingSeamOpen` supplies the stronger
full-preimage open-image proof, independently audited in
`global-plumbing-seam-open-semantic-audit.md`. Neither statement identifies
a smooth boundary, framing, or Casson tower.

An independent direct Lean 4.35.0-rc3 check exited 0 with an empty
diagnostic log. Six independent queries checked source openness,
continuity, cross-port coordinate recovery, injectivity, and both exact
port identities. They reported only `propext`, `Classical.choice`, and
`Quot.sound`, with no nonstandard axiom. The reviewed source and both
recorded direct dependencies retained their hashes throughout.
Commands, hashes, and raw logs are in `research/global_plumbing_seam_semantic/`.
