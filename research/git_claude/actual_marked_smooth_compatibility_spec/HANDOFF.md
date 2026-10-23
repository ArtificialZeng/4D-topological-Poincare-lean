# HANDOFF — CL-ACTUAL-MARKED-SMOOTH-COMPATIBILITY-SPEC

Status: **specification delivered (no theorem claimed).** ACK `949d28485`, report `de7e33b7b`, supersession and
beyond-interior addendum `d64b094c4`; this handoff commit follows.

## Findings for root's split

1. **Immediate 4.3 consumer is (b) piecewise smooth.** p.389 "by general position (of points and arcs in a 2-disk
   and arcs and annuli in a C_j)"; p.379 "mapping cylinder of a piecewise smooth p".
2. **The interior is DONE canonically.** `chartMap_overlap_transition` and `exists_chartMap` are affine and cover the
   whole interior; root's `actual_finite_interior_smooth_atlas` assembles them. My first leaf duplicated this and is
   WITHDRAWN.
3. **Beyond the interior: B1.** No boundary point lies in any interior chart (the sources use strict inequalities).
   - The block boundary has concave plumbing corner tori `T_k = {‖z‖ = ‖w‖ = normalRadius}`. There a naive smooth
     half-space target in ambient coordinates is FALSE (`closedCrossSet = {‖w‖ ≤ r} ∪ {‖z‖ ≤ r}`; `firstRadius r s =
     r + max s 0`).
   - It also has convex outer rims, the rims of the negative face.
   - This is a property of the chosen corner coordinates, not non-smoothability.
4. **B2: Stage seams.**
   - The child `correctedMark` is smooth (an `outerTwist`/`productTwist` rotation).
   - The parent `explicitAttachMap` (`tube_apply` → `periodicFamily`) is only piecewise smooth, breaking at `σ = 0`
     (where it must cross `T_k`) and, for negative kinks, at the `graph` breaks.
   - Seam rims become concave corners in the Stage.
5. **C: Kirby zero framing is SEPARATE.** K1 (no reference 0-framing definition), K2 (the integer framing of the
   explicit tube frame), K3 (`correction sign = −2Σ±1` against the p.390 formula (*)), K4 (the p.390 adjustment).
   Neither B1/B2 nor an interior smooth atlas supplies them.

**Next leaf** (`NEXT_LEAF.md`): `seamCornerLocusTarget`, the EXACT locus where the actual parent attaching tube meets
the parent's concave corner torus, with all normal parameters. It is a proposal: not frozen or proved, and its
uncertainty is recorded.

**Probe.** `probes/runs/001`–`002` (`PortAffine`). This is an interface check of the affine port formulas, not a
deliverable proof.

No push. No models or agents.
