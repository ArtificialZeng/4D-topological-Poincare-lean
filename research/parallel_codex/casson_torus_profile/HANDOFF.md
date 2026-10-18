# Actual whole torus normal profile

The frozen source is `TorusNormalProfile.lean` (SHA-256 in `source-freeze.json`). It imports the independently accepted `TorusWholeChart` object, selected by `environment.json` from `casson_torus_cell_peer_review/evidence/objects`.

## Public API

Namespace `Poincare4D.CassonTorusProfile` has two public declarations:

- `actualCorrectedPoint sign : C(FiniteKinkPorts.OuterTorus 1, S3)` is literally `finiteOuter sign ∘ FiniteSingleCancellation.outerCoordinates ∘ FiniteCorrectedOuterMark.markingTwist sign`.
- `exists_actual_torus_profile sign` produces a same-S3 homeomorphism `G` and continuous `Q : closedBall (0:Plane) normalRadius → Plane`, proves `Q` injective and `‖Q w‖ < 1` on the entire closed normal disk, and gives, for every original torus parameter `p`,
  `sphereHomeomorph.symm (G (actualCorrectedPoint sign p)) = ((height (Q p.2)) * phaseCoordinate (circleCoordinate 1 p.1), Q p.2)`
  as an equality of the underlying two complex coordinates.

The original finite phase is exact, and all complex normal parameters including the boundary are retained. No additional target-containment contract on the raw profile map is assumed. `Q 0` is allowed to be nonzero.

## Proof mechanism

The accepted whole-cell theorem supplies its actual `G`, parameters `τ,R`, and continuous raw normal map `C`. The fixed orthogonal permutation sends real coordinates `[t,z.re,z.im,-height]` to `[z.re,z.im,t,-height]`. The radial formula for `univBall.symm` commutes with all unit-circle multipliers, giving a longitude-independent raw real radius and raw transverse profile.

Continuity is obtained from the actual sphere-valued torus map: the continuous `Q` and real radius are projections of its fixed-longitude section. This avoids claiming continuity of the total radial inverse outside its valid target. A zero real radius would collapse two distinct longitudes, contradicting injectivity of the actual full torus embedding. At normal zero it is positive by `C 0 = 0`, `R > 0`, and `expandedRadius = 33/32 > 1`. Connectedness of the closed normal disk makes it positive everywhere. The sphere equation then identifies it with `height Q`, proves `‖Q‖ < 1`, and identifies equal Q-values with equal full torus points at fixed longitude, proving Q injective.

## Verification and limits

The full source first compiled under official Lean 4.35.0 with no diagnostics. The frozen-source author gate `verify.py` finished FINAL PASS; its result is in `evidence/verification.json`. It freshly compiles this one source, inventories all generated public declarations, checks all their transitive axioms, and freezes actual imported headers, selected cache artifacts/loader sidecars, and configuration hashes. Prior accepted objects are reused read-only, not claimed to be rebuilt here.

This batch does not center Q, extend any normal-profile motion to an ambient product homeomorphism, establish a standard attaching pair, determine preferred framing, or prove Casson/recognition/DET. Those remain distinct downstream work.
