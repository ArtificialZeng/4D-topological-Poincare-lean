# Actual end cap and collar handoff

Owner: Codex actual_common_end_cut. Proof commit: `4bedaee8` (extends `295bbf4e`).
Scope: `research/git_codex/end_rounding_same_cut_comparison/`.

Official Lean 4.35.0 passes with zero warnings for EndConeSlab, OriginalBoxCap and LowerNormalCollar. The all-owned audit now checks 109 declarations, including private/generated declarations; only propext/Classical.choice/Quot.sound are allowed, with no unsafe/partial/implementedBy or mathematical axioms. verification.json binds latest source hashes and receipts; failed local attempts remain recorded.

* `initialSlabHomeomorph`: explicit cone-rounding producer with actual physical time 0≤t≤h, exact initial zero sublevel and deep lower pointwise fixedness. The lower union is with the combined half-ellipsoid cap.
* `range_original_parameters`: exact full range of the unchanged original CutData half-cell reparameterization is rectangularCap. `original_chart_parameters_boxCap` transfers the formula through the original D.χ and original physical extent e/2.
* `lowerNormalCollar`: actual entire original lower region is homeomorphic to negative-unit directions × positive physical cone × nonnegative depth. It retains k=0. The inverse has exact value N+t=c-ε-depth/2.

Next: apply the independently produced positive-cone rectangle-to-half-ellipsoid isotopy on the collar, identity at deep depth, and glue its zero-depth boundary with the cap map. For finite original-chart patching, the positive-cone isotopy must also be identity outside a bounded positive radius; the raw globally radial isotopy does not supply that support. This requirement has been sent to its author and root. DS072 should choose each original CutData positive-energy bound <min(margin, q.R₀²/64), which the already proved exists_cutData permits.

No literal rectangular-to-half-ellipsoid pair homeomorphism, finite simultaneous full-upper attachment or original Poincaré theorem is claimed by this checkpoint.
