# Freeze — CL-ACTUAL-FINITE-CHART-SUPPORTED-EXTENSION

Built by `environment/build.py`: Target-001 and Raw-001, exit 0, zero warnings, std3 axioms. Hashes are in
`TARGET_FREEZE.json`; the generator is `spec/gen_target.py`. Probe run 001 compiled the same Target without receipts.
The only import is the canonical `Poincare4D.FinitePhysicalInteriorCover`. There are no new definitions.

`finiteChartSupportedExtensionTarget`, on the canonical `ChartIndex n`, `sourceSet i` and `chartMap sign i`, the SAME
`FiniteKinkPlumbing.Space sign`, and `FiniteKinkBoundary.boundarySet sign`:
- **(0)** For `K ⊆ sourceSet i` and `h` fixing `Kᶜ`: `h` preserves `sourceSet i` in both directions, and
  `h '' K = K`. Both are DERIVED.
- **(1)–(4)** For compact `K ⊆ sourceSet i` there exist derived membership and `H` with:
  - `H (chartMap p) = chartMap ⟨h p, _⟩`;
  - `H` fixes everything off `chartMap '' (val⁻¹' K)`, which is compact; the moved closure lies inside it; `H` fixes
    EVERY physical boundary point;
  - the inverse pointwise law, and `H.symm` fixation off the image and on the boundary;
  - `H '' (chartMap '' (val⁻¹' A)) = chartMap '' (val⁻¹' (h '' A))` for `A ⊆ sourceSet i`;
  - `Disjoint (h '' A) B → Disjoint (H '' …) (chartMap '' (val⁻¹' B))`.
- **(5)** Every physical-interior `x` has `i`, `p` and `r > 0` with `closedBall p r ⊆ sourceSet i` and
  `chartMap i p = x`.

No preservation, success or desired-disjointness premise. NOT claimed: an unconditional ambient move, Stage PS,
framing, changed `C_j` arcs.
