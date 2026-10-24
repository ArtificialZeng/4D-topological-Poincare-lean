# Actual supported translation and simultaneous avoidance

Author-verified under official Lean4.35.0; all15 owned declarations, generated/private included, transitive closure41404, only propext/Classical.choice/Quot.sound; no owned unsafe/partial/implemented-by/axiom. Exact frozen Target/Raw be5eadbcc unchanged. Five final receipts, zero warnings. Failed builds preserved. Independent semantic review pending; not whole-theorem acceptance.

## Proved
`Poincare4D.ActualSupportedTranslation.exists_supported_translation` constructs the literal `h x=x+ρ x • v` for every sufficiently small vector, from an ordinary smooth compact cutoff with 0≤ρ≤1. A global Lipschitz bound gives η=1/(L+1); existing Mathlib perturbation/inverse theorem supplies the actual homeomorphism. Smooth forward map, exact translation on K, identity off W, compact moved support, and BOTH displacement bounds are proved. `exists_ball_cutoff` constructs a genuine Euclidean4 cutoff for every 0<r<R; outer bump radius (r+R)/2 ensures closed support lies in the requested OPEN ball.

`supportedAvoidanceTarget_holds` consumes Claude110cc9b61 (`family`), choosing one vector smaller than η, the shell distance δ and the requested ε. Inside K exact translation gives avoidance. Outside K the δ separation and displacement bound prevent new collisions. Countable arc/annulus piece families included. `exact_consumer` supplies both frozen targets without a successful homeomorphism/avoidance input.

## Precise remaining assumptions and next consumer
The arcs/annular pieces and their DifferentiableOn proofs, cutoff and positive shell separation are explicit geometric input. The four-dimensional ball cutoff is internally constructed. Actual native Stage arcs/annuli, shell separation on those objects, extension of this specific move to the original quotient, and relative/isotopy/smooth-inverse requirements are not proved here. No claim of specified framing, StagePS, K4, Casson standardness, embedded Whitney/DET, actual handle cancellation or the full original theorem.

Claude is proving the complementary literal original finite-chart extension in `CL-ACTUAL-FINITE-CHART-SUPPORTED-EXTENSION`; the generic extension-by-identity already exists and must be reused. This package supplies its local homeomorphism h. Root next discharges quantitative separation from genuine compact sets and protected-core inclusion, before the same-object assembly.
