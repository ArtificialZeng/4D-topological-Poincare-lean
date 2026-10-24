# Freeze — CL-ACTUAL-FINITE-CHART-ISOTOPY

Built by `environment/build.py`: Target-001 and Raw-001, exit 0, zero warnings, std3 axioms. Hashes are in
`TARGET_FREEZE.json`; the generator is `spec/gen_target.py`. Probe run 001 compiled the same Target without receipts.
The only import is the canonical `Poincare4D.FinitePhysicalInteriorCover`, and there are no new definitions.

`finiteChartIsotopyTarget` assumes:
- every `n`, `sign`, canonical `i`, and compact `K ⊆ sourceSet i`;
- `h : ℝ → Ambient ≃ₜ Ambient` with every `h t` fixing `Kᶜ`, joint forward and inverse continuity, and
  `h 0 = refl`. This is the EXPLICIT local input from root's cutoff theorem.

It gives derived memberships (forward and inverse) and `H : ℝ → Space sign ≃ₜ Space sign` with:
- the pointwise forward and inverse `chartMap` marking at every `t` and `p`;
- joint forward and inverse continuity on `ℝ × Space`, and `H 0 = refl`;
- the compact common support `chartMap '' (val⁻¹' K)`;
- both directions fixed off the support and on the WHOLE `FiniteKinkBoundary.boundarySet` at every `t`, with each
  moved closure inside the support;
- all-time image transport and disjointness transport;
- `(∀ t ≥ 1, h t = h 1) → ∀ t ≥ 1, H t = H 1`.

No success, uniqueness or desired-disjointness premise. NOT claimed: the local isotopy, glued Stage, `C_j`, Whitney,
DET.
