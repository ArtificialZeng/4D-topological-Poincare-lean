# Actual finite-one-kink/global bridge

`FiniteSingleGlobal.lean` compiles in official Lean 4.35.0 with empty diagnostics. All 19 public declaration axiom queries pass and use only `propext`, `Classical.choice`, `Quot.sound`. Source and radial-dependency hashes are in `FiniteSingleGlobal-freeze.json`; both were checked unchanged after the queries.

The constructed homeomorphism is from the complete actual finite one-kink plumbing (outside radius eight) to the complete original one-kink plumbing (outside radius three). The radial map fixes the disk of radius two, hence every port and the complete common generator corridor. Both quotient branches, their coherence, and both global inverses are proved. The final `homeomorph_tube` identifies every circle and complex normal-disk parameter of the actual explicit finite tube with the radius-restricted actual `ExplicitPeriodicTube`; it is a whole solid-torus equality.

The proof does not compare the older `BoundaryPeriodicTube.tube` chosen from a weaker existential contract, and does not identify a parent corrected outer marking as Kirby zero. The parent consumer `FiniteSingleCancellation.lean` independently uses this bridge to construct the actual explicit one-kink/zero-child filled quotient as a closed four-ball. That consumer is owned and checked separately.

Evidence: `direct_FiniteSingleGlobal.log` (empty), `FiniteSingleGlobalAudit.lean`, `FiniteSingleGlobalAudit.log` (19 queries), `FiniteSingleGlobal-freeze.json`. This is the expedited direct-source and public-axiom gate requested for the core proof, not a new aggregate canonical gate.
