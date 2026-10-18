# Actual marked-pair recognition at an arbitrary protected radius

**AUTHOR FINAL PASS.** OfficialLean4.35 fresh whole source zero diagnostics, session62429 exit0; two public declarations and all20 compiled constants, including private/generated proof constants, have transitive axiom dependencies contained in propext, Classical.choice and Quot.sound. The106-line source is frozen at SHA256 `b315fc6370261aa65c82fe6a4a7a9f3c715e9aa268f41d91a43f9e4a3b0b3ab5`.

Namespace `Poincare4D.CassonDesignRealization.ArbitraryFinite`:

- `arbitraryRadiusMarkedPair b hr hR` is an actual homeomorphism from `SingleKinkCancellation.RestrictedFilled b (hR.trans (ExplicitProtectedTube.radius_lt b)).le` to `CassonFiniteStandardPair.OriginalCompactHandle`, for arbitrary `0<r<ExplicitProtectedTube.radius b`.
- `arbitraryRadiusMarkedPair_outer b hr hR p` evaluates the entire old corrected outer solid torus, including the complete normal disk and its rim, to `(⟨p.1,sphere_subset_closedBall p.1.property⟩,p.2)`.

The source point is literally `adjunctionLower (i:=ReferenceCancellation.attachingInclusion r) (SingleKinkCancellation.restrictedTube b ...) (GlobalSelfPlumbing.outerMark b (FiniteSingleCancellation.outerCoordinates (FiniteCorrectedOuterMark.markingTwist (fun _=>b) p)))`. There is no radius equality assumption and no additional framing/standardness input.

Proof: the actual GeneratorRadiusChange filling homeomorphism shrinks a larger radius to any smaller positive radius, supported within a strictly larger protected radius chosen as its midpoint with the protected bound. It fixes every parameter of the entire original outer marking. Comparing arbitrary r with the chosen Fin1 radius, take this homeomorphism or its inverse; the inverse outer formula is proved by injectivity, not assumed. Compose with the inverse of `FiniteSingleCancellation.filledToSingle`, then with the accepted `exists_actual_finite_marked_pair` witness. The actual finite corrected-mark transport and the full marked-pair theorem give the stated parameter equality.

The target/source adjunctions are the original literal ones. The identification of GeneratorRadiusChange.Filled with SingleKinkCancellation.RestrictedFilled is definitional, as already used by the accepted GeneratorFilledRadiusChange chain. There is no replacement of the actual tube by a germ, center circle or unrelated quotient.

This is one authored source. Evidence `arbitrary-radius-evidence/{verification.json,compiled-declarations.json,actual-loader.json,runs.json,hashes-before.json,hashes-after.json}` includes fresh own compilation in an empty target prefix with the shared normal objects directory removed. Only the accepted finite-marked-pair independent peer overlay is reused for old dependencies; exact direct source/object hashes and actual transitive loader provenance are recorded. This is not a fresh rebuild or a new independent review of the old Casson chain.

The consumer is the arbitrary-finite generator localization: take `r=ExplicitFiniteGeneratorTubes.radius sign k`. This module removes the mismatch between that radius and the independently chosen Fin1 radius. It does not itself prove the complete arbitrary-finite splitting/cancellation theorem or any infinite design theorem.
