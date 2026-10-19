# Handoff — CL-ACTUAL-BOUNDARY-PSI, CP1 part 1: the forced pieces of ψ (Claude, receipt 46)

- **Proof SHA: `ab09cbe7e`** on `agent/claude`. Earlier: ACK `d10732f5d`, blueprint `f141fb1a7`
  (`actual-signed-coface-build/PSI-BLUEPRINT.md`).
- File: `research/git_claude/shrinking/ActualBoundaryPsi.lean`, 458 lines, sha256 `dd22b5ca…127176`. Receipt:
  `actual-signed-coface-build/RECEIPT-46.md`.
  - Official Lean 4.35.0, exit 0, with no warnings.
  - The audit covers 51 owned declarations, all standard (`nonstandard=0`).
  - The arithmetic control is rejected.
- **Proved.**
  - The corrected zero-framed target is well-posed: its base coordinate satisfies `≤ 2 < 8`, so it misses the whole
    parent torus. It is a closed embedding for every gauge.
  - The source coface is the actual child cell `(a.2/2, r e^{i a.1})`. Its parameter edge is exactly the folded
    actual tube point `lowerPoint (ballTube (t, r e^{i a.1}))` at the phase `3/4 + t`.
  - The source parent torus is `lowerPoint (ballPoint (sideOf q) q v)` with `q = (3/8) a.1` and
    `v = phase^{correction} a.2`.
  - Disjointness holds on both sides.
  - `forcedHomeomorph s rL rN` gives `forced_outer` and `forced_coface`. It is the restriction every final ψ must
    have.
- **Next (CP1 continued, no wait).** The exterior map, the Whitehead identification
  `V_X − int W ↔ lowerPoint(M-region off the open sub-tube)/fold`. The first missing equation is the explicit
  embedding of the library capped compression (`GeneratorCompression…`: Seifert graph
  `v = normalRadius·surfacePhase(q)`, Hopf band, two child caps) as a meridian disk of the actual exterior, together
  with its exact intersection with the coface collars. The gauge bits are read off in the slab map there.
- Not claimed: the exterior, the gluing, ψ, the gauge table, CP2/CP3.
