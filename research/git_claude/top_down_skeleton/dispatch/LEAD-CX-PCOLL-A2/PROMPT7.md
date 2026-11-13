# LEAD-CX-PCOLL-A2, continuation 6 (lead: Claude, 2026-11-14): split the readout — no continuity for injectivity, window lifts for the embedding

Accepted by the lead's gate `AcceptPCollA2Readout` (commit `f2cb353b6a`): your obstruction (`no_produced_continuous_readout`) refutes the lead's
single continuous real-phase readout — correct, the phase is circle-valued; the lead's route was wrong. Also accepted:
`fundamentalInjectivityProduced_of_readouts`. Same scope, boundaries, prefix `PCA2`, output cap 8 KB, probe first, strikes = official builds.

## Injectivity (no continuity needed): `PCA2ReadoutPieces`, `PCA2ReadoutInj`
`ReadoutLaw` (check its definition) asks only for a left inverse modulo `ℤ`, NOT continuity. So define `R` piecewise by the explicit inverse
formulas with the phase normalised into `[0, 1)` (a discontinuous `Int.fract` is fine here): core → attaching-torus inverse; cone pieces →
the certificate's inverse of `jPolarR2` (injective on the closed box); local and outside pieces → explicit inverses on the extended disk. Decide
which piece a point of the image belongs to by an explicit, computable test on the image point (port-region membership with your proved angular
windows, normal radius, sign of depth), not by choosing a preimage. Prove `ReadoutLaw`; then `FundamentalInjectivityProduced hJ` by your
reduction. If two pieces' images genuinely intersect away from shared endpoints, that is a collision: write the numbers and stop that branch.

## Embedding (per window): `PCA2WindowLift`, `PCA2EmbWindow`
`EmbProduced` is stated per phase window `phaseWindow τ₀` (check its width). On ONE window use the window-dependent lift of the phase
(values in `[τ₀ − w, τ₀ + w]`): the lifted readout is continuous on the image of that window (your obstruction does not apply to a single window
of width < 1 — verify the width and say so). Then: produced map continuous (finite closed cover by phase), injective on the window (above),
lifted readout a continuous left inverse ⇒ embedding; open image from the local homeomorphism property of each piece plus the endpoint
agreement ⇒ `EmbProduced hJ`.
## Close
`PCA2MainS4`: both conditionals with only `SmoothNegProduced` left (via `offTubesAnnulusProduced_of_inj`; if not importable, state the composite
for the owner). Audit `PCA2Audit7`, `REPORT.md`, `HANDOFF.md`. Modules ≤ 300 lines. Final message (≤ 20 lines): status, official exit codes,
exact hypothesis lists, `HANDOFF.md` path.
