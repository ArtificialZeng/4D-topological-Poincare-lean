# Independent review of free normal-loop classification

**FINAL PASS.** Both fresh complete-source checks have empty diagnostics;
all 9 public queries use only `Classical.choice`, `Quot.sound`, and
`propext`. All 4,986 actual import-header sources and 5,025 tracked hashes
are unchanged. Forbidden tokens and unresolved imports are absent; both
frozen proof hashes match.

The complete frozen proof and raw winding-transport dependency were read
without editing author or canonical sources. The target is
`research/free_normal_loop_classification/FreeNormalLoopClassification.lean`,
SHA256 `0f44176ccc8bd30386a8761d21c87454b1efd61f1c20eb4dc18b596298f53ab5`,
with 9 public declarations. The raw dependency is `NativeWindingTransport`,
SHA256 `09b230cc476690987cc9ab60ac249d51b3a1fe65107be315d621e79a3caf587e`.

## Mathematical checks

* The input normal circle maps have arbitrary, possibly unrelated values
  at source zero. There is no equality or positive-real condition on those
  target basepoints. Both maps do have the common codomain
  `PuncturedDisk r`; their pointwise radii, including at source zero, need
  not coincide. This is not a comparison of unrelated codomain types.
* `phaseCenteringHomotopy` is the actual continuous joint formula
  `ρ(z) - t * lift(ρ(0))` in the target circle. The real representative is a
  fixed constant. At time one its circle value is exactly `ρ(z)-ρ(0)`.
  Thus centering is connected to the original map by a real free homotopy,
  rather than an asserted equality of loops with different basepoints.
* The raw native-winding transport is proved using actual real path lifts
  and the endpoint-difference formula. The winding-isomorphism injection
  in this source is applied only after both interval loops are truly based
  at zero. Unwrapping `End.asHom` gives actual equality of the path classes.
* `pathToCircle_centeredLoop` checks the whole circle, using the actual
  surjectivity of the interval quotient; it includes the identified ends.
  The based homotopy then descends to a free homotopy of centered maps and
  is joined to the two explicit centering homotopies.
* Contractibility of the radial interval is not assumed. Its nonempty
  witness is the actual radius of `α(0)` under the existing polar
  homeomorphism; convexity gives genuine contractibility of `Ioc 0 r`.
  Both radial maps are homotoped through that interval to the same point.
* The phase and radial homotopies are paired and composed with the actual
  polar inverse. The two endpoints are checked pointwise with its true
  inverse identities. Consequently all intermediate normal values remain
  nonzero and inside the same closed normal disk.
* The terminal peripheral statement uses the existing literal
  `outerMark` graph and its actual homotopy in the complement of the whole
  immersed core. It does not only give a normal-coordinate decoration.

No mathematical repair is requested. The proved implication is equal
native normal winding implies free homotopy, then actual core-complement
peripheral homotopy. This source does not prove an ambient-isotopy theorem,
a converse classification of arbitrary curves in the whole complement,
or a preferred-zero-framing identification.

## Independent verification

The peer checker recompiles the entire raw `NativeWindingTransport` source
and then the entire target source into peer-owned objects using official
Lean 4.35.0. It places those objects first in `LEAN_PATH`, queries all 9
public declarations, and checks all actual import-header source hashes,
configs, provenance and freezes before and after. No author object is used
for either freshly checked source. The terminal result is retained in
`evidence/verification.json`, with explicit queries in
`evidence/AxiomAudit.lean`.
