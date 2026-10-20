# Simultaneous finite ambient transversality — author result

Task `CX-SIMULTANEOUS-FINITE-AMBIENT-TRANSVERSALITY`.
Status **AUTHOR_KERNEL_AND_ALL_OWNED_PASS**, independent semantic acceptance
separate. Namespace `Poincare4D.SimultaneousFiniteAmbientTransversality`.

## Exact original-geometry contract

The main theorem is `exists_simultaneous_finite_ambient_transversality`.
Inputs are finite I, positive OLD radii r_i, actual OLD whole smooth tubes
`T_i : NormalSphereProduct(r_i) ≃ₘ⟮NormalProductModel,𝓡∂4⟯ O_i`
in the SAME actual T2 four-dimensional smooth halfspace X, PAIRWISE DISJOINT
ranges of the ORIGINAL zero spheres, finite original comparison maps f_j,
their original smoothness and existing genuine normal frames, and epsilon_i>0.

An optional original closed protected set C may be supplied with genuine
original-zero avoidance. It is not a desired support/fixing certificate.
For the unprotected contract take C=empty: closedness and zero avoidance are
immediate, so this adds no substantive input to the requested unprotected
finite-family statement.

The theorem INTERNALLY chooses positive rho_i<=r_i, then actual original
normal coordinates a_i with norm a_i<epsilon_i AND norm a_i<rho_i/4. It builds
ONE actual ambient family `simultaneousAmbient D t : X ≃ₘ X` from that produced
D. It proves:

- the SAME real compact core union works for all times;
- time zero is identity on ALL X;
- joint C∞ in X and time, pointwise identity off the common compact core;
- for EVERY i and EVERY old sphere point u, the SAME time-one map takes
  old zero_i(u) to ORIGINAL `T_i(a_i,u)`;
- the whole moved original sphere family is still pairwise disjoint;
- every moved_i against every UNCHANGED original f_j is truly transverse,
  with both literal parameter meetings and literal point intersections finite;
- the ORIGINAL protected C is pointwise fixed by the SAME global family.

`simultaneousProductDiffeomorph D` is additionally a GENUINE time-preserving
C∞ diffeomorphism of X times the REAL time axis. Both its forward map and
its actual inverse are jointly C∞. Thus the whole isotopy, including joint
inverse regularity, is explicit; this is not merely separate per-time maps
or `forall i, exists a different local isotopy`.

## Genuine simultaneous geometry

`SeparatedTubeSupports` is PRODUCED data, not a caller premise of the final
theorem. The accepted `exists_finite_separated_tube_radii` supplies actual
radii from compact OLD zero separation and actual OLD whole-tube continuity.
The true smaller supports are literally
`K_i = old T_i(normal norm <= 3*rho_i/4 times ENTIRE old S2)`.
Their compactness, original-O containment, pairwise disjointness and original
C-avoidance are proved. No separation of expanded old tubes was assumed.

The OLD T_i, OLD normal ball r_i, OLD zero sections and OLD normal-coordinate
formulas remain unchanged. The already proved plane flow uses smaller cutoff
rho_i, but is genuinely restricted to the OLD larger ball r_i. Invariance of
that larger ball follows from actual inverse/stationarity, not an invariant
ball certificate. No new ODE or Sard mathematics is duplicated.

For each i external DeepSeek DS092 chooses ONE a_i transverse to ALL f_j.
The actual controlled local ambient map is then built internally from that
same a_i. Its genuine bijectivity plus pointwise exterior identity proves
that it preserves its OWN entire K_i. Pairwise true core separation implies
it fixes every OTHER K_k pointwise. These are proved statements, not assumed
mutual-protection certificates.

The global map is a literal `List.rec` finite composition over the Nodup
`Finset.univ.toList`. `finiteAmbientCompose_on_core` proves the SAME composite
agrees with its OWN local map on ALL points of each K_i, at ALL times. The
proof uses real own-core preservation after moving a point, and exact
other-core fixing, so later factors cannot undo an earlier sphere move.
Original zero_i is proved in K_i. Exact simultaneous endpoint formulas and
actual moved-map transversality are then derived with correct dependent
meeting-equality transport. No arbitrary tangent fibers are identified.

## Actual physical-end consumer

`exists_actual_level_simultaneous_ambient_protecting_ends` uses the SAME
literal `FullLevel U g t` in its actual canonical regular-band C∞ atlas.
The two physical ends are the ORIGINAL boundary restrictions in original W.
Their intersection with the original level is proved CLOSED from genuine
native boundary closedness and `CappedBoundary.boundary_eq_ends`, followed
by the original level inclusion. Genuine original-zero native-interior
geometry supplies their avoidance internally. Thus the SAME simultaneous
family fixes BOTH actual physical ends pointwise, at ALL real times.

This consumer still explicitly needs the supplied ORIGINAL same-level zero
family to be pairwise disjoint, genuine whole smooth tubes, and original
comparison-map smoothness/frames. It does NOT claim these data have already
been constructed for arbitrary independently transported Morse handles.
The native-interior hypothesis is genuine source geometry, not a desired
support or ambient-fixing conclusion. Existing actual JointFamily/native
and same-band transport lemmas can supply it in matching cases; this file
does not silently posit an unproved global middle-family supplier.

## Source, compiler and attribution

Nine mathematical sources plus Audit actually compile with official Lean
4.35.0, exit 0, ZERO warnings. All 128 new Codex-owned declarations, including
private/generated declarations, pass transitive standard-three-axiom checks
and reject unsafe, partial, implementedBy and owned mathematical axioms.
Exact current source SHA256s, commands and selected matching-source success
receipts are in `verification.json`; exact #check types and #print axioms are
in the selected Audit log.

The strict initial gate correctly rejected equation-compiler-generated
`finiteAmbientCompose._unsafe_rec`. The implementation was changed to direct
`List.rec`, with the SAME literal composition and mathematical proofs; the
final gate passes without any relaxation. This was an actual repair, not an
ignored generated-unsafe exception. Failed diagnostics remain locally.

Reused original ambient proof: `7478865e6aca70062a1ad0fd0305243d04fddae6`.
Reused finite original-tube separation proof:
`819e4ab04abf5bd50139b4e5c6d3d42d671aabe1` (internal Codex progress_deepseek,
not external DeepSeek). Reused external DeepSeek DS092 proof:
`dc97edbe98c82878e4eb90918ad1611ce33effb6`, two sources / three separately
audited declarations, mathematical attribution preserved. Those three are
REUSED here, not new DS work or Codex mathematics. No reference library was
rebuilt; no old mathematical source was modified.

## Precise remaining consumer inputs and boundaries

The main missing original-Morse supplier remains actual SAME-level whole
belt tubes with pairwise disjoint OLD zero ranges. Distinct spheres disjoint
in original W at different energies do NOT automatically remain disjoint
after different transport maps/times. This theorem must not be used to
assert such a supplier exists. It establishes the exact finite ambient
general-position step ONCE that real geometry has been supplied.

Further faithful handle replacement needs actual extension of this level
isotopy through an original regular collar and then the existing adjunction
transport, so original attaching data and framing correspondence are retained.
The generic adjunction transport itself already exists and should be reused.

No full gradient-trajectory general position, critical-value swap, common
middle-level construction, working-group/triviality assertion, signed
intersection cancellation, dual spheres, Whitney boundary-framing extension,
Whitney disk/move, Casson/DET, 2/3 cancellation, proper product or original
Poincare theorem. X and original W are NEVER made globally boundaryless.
