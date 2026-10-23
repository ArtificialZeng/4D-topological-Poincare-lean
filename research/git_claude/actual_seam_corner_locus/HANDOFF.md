# HANDOFF — CL-ACTUAL-SEAM-CORNER-LOCUS

Status: **DONE (author-compiled).**
- ACK `af16c8904`, freeze `132d022f9`, proof `3576b7b30`; this handoff commit follows.
- Gate-001: ALL23, std3, `@exactRaw`, zero warnings; root's interior-smooth, collar and boundary-layer modules are not
  imported.

## Consumer API (module `SeamCornerLocus`, namespace `Poincare4D.ActualSeamCornerLocusProof`)

- `seamCornerLocusTarget_holds` (frozen `cornerTorus`, `tubeCornerParams`).
- `tube_mem_corner_iff sign k j p`: the finite tube meets kink `j`'s corner iff `j = k` and the protected tube meets its
  corner.
- `family_corner_iff negative z q`: the single-kink corner locus of `periodicFamily`, for EVERY transverse `q`.
- `periodicFamily_first_half` and `periodicFamily_second_half` (every `q`), `localPoint`, `localPoint_formula`
  (`rfl`), `localPoint_realization` (`polarMap`), `polar_corner_iff`, `port_not_corner`, `cornerSet`.

For the `LEAN_PATH`, see `environment/environment.json`: own objects, then root's sealed `083d11666` environment.

## Not done

A corner locus is not piecewise smoothness or framing. Sign-specific counts are not proved; a sketch is in
`REPORT.md`. The piecewise-smooth seam decomposition, Kirby K1–K4, 4.3, CH and DET remain open. No push. No models or
agents.
