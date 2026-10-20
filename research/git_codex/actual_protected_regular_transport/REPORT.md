# Actual prescribed-low-cut regular transport

## Proved scope

For the unchanged native capped W and an arbitrary specified real d<a<b, the terminal `Poincare4D.ProtectedRegularTransport.exists_actual_protected_regular_transport` constructs its field, complete solution family and constant-time ambient/sublevel homeomorphism from the original smooth g, compact sublevels, original bottom/top baseline identities, and genuine three-stratum regularity on [a,b]. Its output `ProtectedTransport U g d a b` contains:

- an actual `OrderedInteriorSlabs.RegularTransport U g a b`;
- its exact depth is the requested d;
- its field's CLOSED support is contained in the original open set {d<g};
- every actual complete trajectory starting in {g≤d} is constant for every real time;
- the ambient map and its inverse fix every original point of {g≤d};
- the actual sublevel restrictions fix those same literal points;
- each original physical end is preserved, separately, by both ambient directions.

## Construction and source correspondence

`ProtectedScalarCutoff` uses the ordinary smooth transition at e=(d+a)/2, not a chosen global minimum. It is zero on (-∞,e] and one on [a,∞), with values in [0,1]. `ProtectedSlabField` multiplies the ACTUAL static field supplied by 202f637e58ebd3d5ef42d7a046fcfe36c4e0fd24 by this scalar function of g. The slab rate, global derivative bounds, end tangency and slab nonvanishing are individually proved. Closed support is first bounded by {e≤g}, then by {d<g}; multiplying the old field also retains compactness. `ActualProtectedRegularTransport` applies established native compact-support ODE completeness to this SAME explicit field. The established slab realization supplies global joint continuity. Constant times a-b and b-a give inverse ambient maps, whose literal sublevel restrictions are derived from the original scalar flow bounds. Stationarity uses the proved closed-support avoidance and actual complete-flow stationarity.

This is a standard smooth cutoff/integration argument on the actual manifold with boundary; the native whole W was never given a boundaryless instance. P has the same genuine smooth manifold/T2 assumptions as the established actual field supplier. No collar-constant formula for g is added.

## Consumer and limits

This discharges the regular-gap compatibility supplier for a future proper exhaustion: unlike the old regular transport, which only chose some unknown lower depth from the old field's compact support, the new transport fixes ANY prescribed d<a. Existing field/product/transport definitions remain unchanged; the new transport is honestly a different map.

The result does not supply a countable locally finite handle decomposition, coherence of all future critical attachments, Whitney disks/moves, handle cancellation, DET, smoothing or the original Poincaré conclusion. Those are independent remaining dependencies.

## Verification

Official Lean 4.35.0 source and all-owned audit records are in verification.json and build/. Exact terminal types are printed by Audit.lean. No independent peer acceptance is claimed by this author report.
