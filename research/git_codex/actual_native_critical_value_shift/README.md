# Actual native critical-value perturbation

Contributor **Codex**. Real successor consumer: actual finite critical-value separation and then relative index ordering. This module constructs a **new actual function**; it does not require g'=g or an entire-flow-invariant cutoff.

## Real mathematical result

Entry `ActualNativeCriticalValueShift`, namespace `Poincare4D.ActualNativeCriticalValueShift`.

`eventually_exists_actual_critical_value_shift D0 D hc hp` starts with the original `OriginalMorseData U g f0 f1`, supplied original five-dimensional Morse chart D, a genuine native critical point D.p, and g(D.p) in (a,b). For every sufficiently small real ε it internally produces g', compact interior K, and **every field of `OriginalMorseData U g' f0 f1`**.

It proves:

- g'(D.p)=g(D.p)+ε; every other old critical value remains unchanged.
- All native critical locations are exactly unchanged, and all old critical Morse indices are exactly unchanged.
- g'=g outside the actual K and outside the supplied original D.χ.target.
- The actual K lies in the original native interior, so neither entire physical end is touched. Exact original f0/f1 values are retained.
- The original protected noncritical neighborhood is unchanged. The new product neighborhoods are precisely old bottom/top neighborhoods minus K; these are open, still contain the **whole** physical ends, and satisfy their original complete product formulas with unchanged f0/f1. No unproved positive-distance assertion about the whole old neighborhoods is inserted.
- Properness, compact sublevels, global nondegenerate Morse property and finite critical locus on compact sets are genuinely re-proved.

`eventually_exists_actual_morse_strip_shift` additionally gives a true native `MorseStrip` on any chosen original regular-endpoint slab, not only smoothness or ModifiedWithin. `exists_arbitrarily_small_nonzero_actual_shift` proves that every η>0 permits 0<ε<η with g'≠g, so this is not the neutral ε=0 case.

## How Boundaryless is avoided

Reference `DifferentialGeometry/Topology/Morse/Rearrangement/DistinctValues.lean:107–253` proves the analogous shift using global Boundaryless. Here the actual old critical point is proved interior from original data. The genuine existing `DifferentialGeometry.Manifold.interiorChart` gives a PartialDiffeomorph on that **original W**, without making W boundaryless. Its coordinate model is the actual native five-dimensional real vector space. The supplied D bounds the allowed original spatial support; its normal-form machinery need not be reconstructed because the stronger already-proved original finite-on-compact field directly supplies local isolation.

A first real compact bump neighborhood has finitely many old critical points. Removing the closed finite set of the others gives an actual isolating open neighborhood. A second genuine smooth bump β has compact support inside that neighborhood and the original chart region. Its transition set `tsupport β \ interior {β=1}` is compact; its image in the true interior chart is a fixed compact Euclidean set. Actual derivative continuity and compactness yield uniform eventual nonvanishing of dF+ε dB. Near β=1 the function germ is exactly g+ε; outside support it is exactly g. These **proved** alternatives imply the critical/nondegenerate/Hessian-index statements. No desired local isolation or regularity is an input to the actual terminal.

Existing MonotoneShift germ congruence is reused. Two unchanged reference sources, RelativePerturbation and MonotoneShift, were actually compiled into this new scope only because their objects were missing. Source-bound receipts record their original paths/hashes. Existing predecessor objects are linked read-only into this scope's dependency overlay; `prepare_predecessor_overlay.py` reproduces those links without modifying any predecessor.

## Verification and exact limits

All six mathematical sources plus Audit actually compiled with official Lean4.35.0, zero warnings. All **31 owned declarations**, including constructor proof terms/generated helper, passed the standard-three gate and unsafe/partial/implementedBy/owned-axiom rejection. Exact current bytes and accepted receipts are tied in verification.json; the Audit log prints the complete true original signatures.

This is author-compiled. It has not independently established finite distinctness, arbitrary index reordering, handle cancellation, Whitney disks/moves, DET, proper-product recognition or the original Poincare theorem. Those are separate consumers. Original compatible smoothness remains a real precondition; no smoothability result or smooth-Poincare claim is made. No old source, architecture or numerical project completion was changed; no public push.
