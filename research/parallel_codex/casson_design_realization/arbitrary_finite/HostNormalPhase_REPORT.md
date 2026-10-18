# Actual finite-host normal phase

The274-line source `HostNormalPhase.lean` is frozen at SHA256 `ef6651cd15c727014444f8d6ce83dc17cd6b51654da5ce58e7c9b7c7fb12bc85`. OfficialLean4.35 development compile48079 completed exit0 with zero diagnostics. **AUTHOR FINAL PASS**, fresh session32468 exit0: whole source zero diagnostics; 10 public and all50 compiled constants including private/generated proofs use only propext, Classical.choice and Quot.sound. The 9 selected source/control/direct-cache hashes stayed fixed; 5641 actual module loader paths were recorded. Author evidence is `host-phase-evidence/verification.json`.

Namespace `Poincare4D.CassonDesignRealization.ArbitraryFinite`.

`HostBase n` is the literal planar set `‖z‖≤R` and `7/4≤dist z c_k` for every finite block center, with `R=FiniteKinkPorts.outerRadius n=4(n+1)` and `c_k=4k`. It is independent of the still-developing parent decomposition. The actual product host maps into this set by its base projection.

The continuous cutoff is `χ(z)=min 1 (max 0 (R−‖z‖))`. It equals1 on the entire radius-(R−1) disk and0 on the entire radius-R circle. For each k, set `ζ_k(z)=z−χ(z)•c_k`. Every ζ_k is proved nonzero on HostBase: in the inner region it is z−c_k and the actual hole-distance lower bound applies; outside that region, ‖z‖>R−1>‖c_k‖ while0≤χ≤1. Thus normalization to Circle is genuinely continuous, with no chosen nonvanishing phase as an input.

`hostPhase sign:C(HostBase n,Circle)` is the product of these normalized vectors raised to `phaseExponent(sign k)`, where `phaseExponent b=if b then−2 else2`. `hostPhase_outer sign z` proves exact equality to `phaseCoordinate(circleCoordinate n z)^(-FiniteCorrectedOuterMark.correction sign)` on every original outer-circle parameter. It is the inverse of the corrected-mark phase; this does NOT say the corrected mark is raw-fixed.

`innerBase k z=c_k+(7/32)•z` is the literal inner parameter. `innerHostPoint k z` proves the entire original radius8 circle maps into HostBase on the exact radius7/4 interface, including separation from every other block. The local entire closed radius8 disk lies inside radius R−1, so χ is exactly1 there.

`innerPhaseExtension sign k:C(closedBall0Plane(outerRadius1),Circle)` is the actual product of all OTHER normalized center factors, each to its signed integer power. Other centers are at distance at least4, while the localized entire disk has radius7/4, so every denominator is proved nonzero over the WHOLE closed disk. `hostPhase_inner sign k z` gives the full formula

`hostPhase sign(innerHostPoint k z) = phaseCoordinate(circleCoordinate1 z)^(phaseExponent(sign k)) * innerPhaseExtension sign k⟨z,...⟩`.

`phaseExponent_eq_neg_correction_one b` identifies the own factor with the inverse of the accepted one-kink correction. Consequently this is the precise phase needed to match the host with each local corrected marked pair after postcomposing its compact-handle normal factor by the whole-disk extension. The complete actual host/product gluing remains the downstream consumer; it is not asserted in this phase-only module.

All ten handwritten public definitions/theorems and the private geometry/normalization proofs belong to this one source. Frozen old sources, shared environment and other agents' files were not edited. The author gate excludes the shared normal objects directory, reuses only the accepted finite-marked-pair independent peer overlay for old native/canonical/reference dependencies, records exact direct source/object hashes and actual loader provenance, and does not claim an old-library rebuild.
