# Independent semantic audit: PlumbingInwardRadialBridge

Result: **pass, no correction requested**, with no source edits.

Frozen source: `formal435/Poincare4D/PlumbingInwardRadialBridge.lean`, SHA-256 `13c71fd708ec559958626be755aa4009134bac04859629b98e7441f0241db56d`.

Local normalization is an actual formula: apply the previously proved radial collar inverse, replace its time by zero, then apply the actual collar map. Both phases and the signed lateral parameter are preserved. The existing explicit homeomorphism proves continuity; no inverse or radial recovery is postulated. Its image has height exactly 1. `local_homotopy_recover` recovers every actual non-axis local point from its computed time and normalized point by the original local homotopy. Conversely, `normalizeLocal_homotopy` recovers any unit-height starting point after flowing for an actual time in `[0,1)`. Its image-membership argument is a proved positive-height fact, not an additional geometric premise.

Outside normalization fixes the actual pair-of-pants base and changes the nonzero normal to `r / norm(normal)` times itself. The nonzero domain supplies the needed denominator and yields a continuous, actual radius-`r` normal. The computed time is `1−outsideHeight`; its use of the `negative=false` height bound only proves an outside-coordinate inequality that is independent of the sign. Both outside recovery identities concern the original normal contraction, with the full normal direction retained. The final collapse time 1 is correctly excluded.

The two normalizations are compared on the actual **signed** ports, with arbitrary nonzero normal. Outside normalization is literally the normalized port. The local equality is derived using the original homotopy's proved signed-port formula, its exact recovery, and the local normalization-after-flow identity. `normalize_port_coherence` then uses the real adjunction relation to equate the two normalized representatives in the global quotient. This is whole-port coherence, not just the central core or a phase-free calculation.

The module supplies continuous piecewise normalizations, actual computed times, both inverse identities, and the compatibility required for a future quotient descent. It does not itself construct that global descended inverse or assert a global boundary collar, framing, or manifold recognition theorem.

Independent verification: full source directly elaborated with Lean `4.35.0-rc3`, exit 0 and an empty diagnostic log; eight selected meaningful public axiom queries exited 0 with only `propext`, `Classical.choice`, and `Quot.sound`; source plus five relevant dependencies retained all six pre/post hashes. Evidence, exact queries, and machine-readable results are in `research/plumbing_inward_radial_bridge_semantic/`.
