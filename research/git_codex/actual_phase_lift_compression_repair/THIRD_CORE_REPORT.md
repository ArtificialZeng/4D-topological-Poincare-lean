# Original third-core attachment track: exact torus incidence

Status: AUTHOR_VERIFIED. Six final official Lean4.35 receipts exit0, zero warnings; ALL46/private0/generated17/closure81245; std3/safety/exact-raw PASS. Original 4D topological Poincare remains OPEN.

## Exact scope

Freedman1982 printed pp.385 and388 uses the extended core, including the connecting mapping cylinder. The bare depth-two block core is not silently substituted for that object. The frozen target is `Poincare4D.ActualThirdCoreTrack.thirdCoreTrackTarget` (freeze d3cfa6719).

For EVERY original LevelTree T and actual depth-two child w, the literal original map
`blockIn T 1 parent (FiniteKinkRetraction.homotopyFun sign (t, explicitAttachMap sign count kink (z, normalZero)))`
meets the SAME `TorusNeighborhood.innerTorPoint` if and only if:

- t = 1/8;
- z is ONE explicitly constructed original child-circle source parameter;
- both torus phases equal the original signed generator phases `facePuncture`.

Both directions and all original source parameters are retained. `thirdCoreTrack_at_crossing` supplies the actual hit with a concrete `crossingSource`, rather than using an existence premise. No NoTerminalVertices premise is needed once the original child w is supplied.

## Proof and actual suppliers

1. Original inner radii are (7/64,3/16). Under the ORIGINAL clipped-radial SDR these come from boundary radii (1/8,7/36) at time1/8. The old boundary torus with second radius3/16 would give a different torus. `actual_boundary_ray` proves the exact formula; `original_inner_torus_as_track` transfers it through the original signed plumbing and actual block quotient.
2. `original_coreCircle_crossing` computes the original periodic generator in that boundary face. Its local longitudinal coordinate is5/72 (positive kink) or3*pi/2+5/72 (negative kink), and its two angular phases remain the original facePuncture. The outside half cannot hit this torus because an actual port coordinate would have radius1/4.
3. `original_coreCircle_at_crossing` and `original_attach_at_crossing` supply the literal original source parameter. No boundary circle is replaced by an arbitrary homotopic loop.
4. Existing `ThreeStageMeridian.track_props` excludes the terminal SDR time. Existing `track_injective` recovers the time and original boundary point. Original generator-tube injectivity recovers z; original block embedding transfers equality into the SAME tower quotient. These prior producers are reused, not reproved.

## Remaining mathematical obligations

This closes the original attachment-track incidence input. It does NOT yet supply:

- a compact truncated EXTENDED third-core source/map including its child disk, with the exact intended boundary and a proved image in the required smooth ambient footprint;
- native smooth parametrization/transversality of that original track at the unique point, and the oriented unit coefficient;
- avoidance of every other ramified third-core piece by a complete assembled dual;
- generic-position perturbation preserving all prescribed markings, finite signed/group-labelled residual intersections, or embedded framed Whitney disks;
- six-stage reembedding, infinite Casson standardness/design/shrinking, DET, unconditional actual handle cancellation/product, or smoothing.

The radial derivative near the crossing can be attacked from the actual formula: first radius (1-t)/8, second radius (1+t)r - t/4, with r the original boundary longitudinal radius. This suggests a nonsingular2x2 Jacobian; it is a NEXT proof obligation, not an accepted native tangent result. Preserve source parametrizations and the existing marked chart when proving it.

Independent semantic acceptance is pending. The existing Claude-Q bounded review of earlier opposing/transverse milestones is not automatically acceptance of this new continuation. All failed iterations and existing WIP are preserved.
