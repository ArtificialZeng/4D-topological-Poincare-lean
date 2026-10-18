# Actual local/outside radial normalization and signed-port coherence

Frozen source `formal435/Poincare4D/PlumbingInwardRadialBridge.lean` SHA-256:
`13c71fd708ec559958626be755aa4009134bac04859629b98e7441f0241db56d`.
Official Lean 4.35.0-rc3 build passes (3428 jobs, zero warnings). All 34 public
declarations are included in the axiom audit and depend only on propext,
Classical.choice, and Quot.sound. Six tracked source hashes stayed fixed
during final build and audit. No frozen dependency or aggregate was edited.

`normalizeLocal` uses the actual local collar inverse and replaces its time
coordinate by zero, retaining the actual signed radius and both actual
phases. Its continuity follows from the actual local collar homeomorphism.
`localTime_eq_inverseTime` identifies its recovered time with the actual
global height coordinate. `normalizeLocal_height` proves unit height.
`local_homotopy_recover` recovers every actual non-core local point using
the original local homotopy; `normalizeLocal_homotopy` proves the opposite
composition on every actual unit-height point, with the needed non-core
membership itself provided by `local_homotopy_mem_image`.

`normalizeOutside` preserves the actual outside base and sends w!=0 to
(r/norm w)*w. It is continuous on the proved open nonzero-normal locus,
has height one, and its computed time is the same actual global inverseTime.
`outside_homotopy_recover` and `normalizeOutside_homotopy` prove both
compositions for the original actual outside homotopy.

`localPorts_mem_localImage_iff` and `outsidePorts_mem_outsideImage_iff`
identify the common actual port domain exactly by a nonzero normal.
`normalizePorts` is the actual unchanged-base, unit-normal-radius port map.
The original actual port homotopy identity and the proved recovery formulas
give `normalizeLocal_port`, including both signed right/left plumbing cases.
`normalize_port_coherence` is the exact actual quotient equality needed to
descend the two normalizations to the global space; it is not assumed as a
constructor field or restricted to a central curve.

This supplies explicit radial inverse pieces for a subsequent global inward
collar. The whole open-target quotient normalization, its joint topology,
and global homeomorphism are separate consumers; no global collar, manifold
recognition, smooth rounding, framing comparison, or Casson-handle theorem
is asserted by this module alone.
