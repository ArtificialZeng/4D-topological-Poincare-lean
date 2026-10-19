# Independent semantic review: actual cap meridian

PASS with no requested source repair. I did not author any of these six project
sources or eight reference sources. This is an internal Codex nonauthor review,
not an opposite-engineer Claude review, root receipt, or canonical promotion.
All 1,184 project-source lines and all eight full unchanged reference bodies
were read. The native prerequisites below were inspected at their actual source
paths as well as bound by the loader and hashes.

## Original objects and boundary (CapFreeBoundary)

* Lines 15–27 define the literal original free face and open free face; the map
  back to the original CompactHandle is the subtype inclusion. No new topology,
  chosen abstract torus, or cap is supplied as a premise.
* Lines 29–104 prove preservation of intrinsic bidisk interior/boundary using
  finite-dimensional invariance of domain. They do not assume that an arbitrary
  marked-pair homeomorphism preserves each normal radius.
* Lines 108–204 connect the SAME native cap through the actual filled-block
  quotient, local cancellation, original tube/collar avoidance, and phase map.
  Local child points cannot be on the retained outer face; the cancellation's
  shifted base disk is strictly inside its larger base disk. Thus intrinsic
  boundary preservation really singles out the normal face. The phase has norm
  one, and the positive normal scaling cancels. `cap_free_boundary_iff` is
  bidirectional on every original cap point, not just on a selected curve.
* Lines 208–250 prove strict original base bound on the whole cap and a closed
  embedding of its entire free face in the original open free solid torus.
* Lines 254–305 use exactly `ArbitraryTree.cap sign k q` at source base zero
  and source normal `normalRadius • w`. The complete native parent/cap
  intersection theorem and original cap injectivity exclude the whole co-core
  disk from the whole parent block: its source base zero cannot equal the
  positive-radius outer source circle. The parent core is the actual signed
  finite core, whose whole retained boundary is `(z,0)` in this same handle.
* Lines 308–410 take a positive minimum separation of these two compact ranges
  and perform a sufficiently small NORMAL-only contraction. The boundary stays
  `(z,0)`, normal coordinates become strictly interior, and disjointness remains.
  Neither disk is assumed embedded or smooth for the later degree argument.

Actual native identities were checked in
`Poincare4D/Freedman/Casson/TreeRealization/ActualFiniteCaps.lean`, notably
`capCoordinates`, `cap`, `cap_trace`, `block_mem_cap_iff`, `block_outer`, and
`outer_not_mem_cap`, and in `FiniteCancellation/FiniteMarkedPair.lean` at
`localPair_boundary_preimage`. They are the literal accepted860 source/main
pairs in `evidence/mathematical-inherited-pairs.json`, not a new flat shadow.

## Difference, cone, and degree

`BidiskDifference.lean` uses the actual difference of the two disjoint disks,
nonzero on the WHOLE bidisk. Its three subsequent interpolations are asserted
nonzero ONLY on the whole bidisk boundary. On the first face the base norm is
one versus strictly less than one; on the second face the original parent
normal is strictly less than one versus the cap normal norm one. The shear
interpolation retains these separate witnesses. For the cone interpolation,
the second-face endpoints coincide exactly, while the first coordinate already
excludes zero on the first face. No interior interpolation nonvanishing is
used. Contractibility applies to the domain of the original nonzero difference,
then the three genuine punctured-space boundary homotopies transport that
nullhomotopy to the cone product.

`ConeProductCoordinates.lean` builds an actual continuous linear coordinate
isomorphism using the two NATIVE product charts and a proved real/complex
reshuffle. It does not identify a chosen native orthogonal equator with a
literal coordinate plane. The circle cone preserves norm, has its only zero
at zero, is positively homogeneous, and agrees with the circle map on the
unit sphere. Two applications of the native product-degree theorem yield
exact equality to the ORIGINAL circle degree.

`ProductBoundaryDegree.lean` uses a positive radial parameter into the entire
bidisk boundary (the max/product norm), not just one boundary face. Its precise
normalization identity identifies the composed direction map with the actual
double-product sphere map. Nullhomotopy forces its degree zero; the proved
product-degree identities then give circle degree zero. The native
`CircleDegreeWinding.degree_eq_native_winding` applies to arbitrary circle maps
without a basepoint restriction, and the genuine native winding-number
isomorphism makes the corresponding fundamental-group element the identity.
The based path/circle correspondence then yields an actual circle nullhomotopy.
This is stronger reasoning than a signed intersection sum, with no zero-degree
or nullhomotopy certificate as input.

The eight newly rebuilt references retain their original full source bytes.
Their suspension/Mayer–Vietoris naturality, product interpolation and degree
identities, affine coordinate transport, sphere approximation, and disk radial
quotient proofs were read in full. The disk extension theorem used here requires
only the supplied nullhomotopy and descends its reversed homotopy through the
actual radial quotient; no extra sphere-connectivity assumption is substituted.
The unrelated higher-connectivity theorem in that verbatim file is also included
in the all-owned native audit but is not needed as a special hypothesis here.

## Actual filling and both signs

`BidiskMeridianFilling.lean` chooses the NEGATIVE cap normal circle in actual
real/complex coordinates, proves the cone's exact boundary equality, and obtains
its disk by the native nullhomotopy-to-extension producer. It negates the result
back, retains the original base component of G on the ENTIRE disk, and proves
boundary equality for EVERY original unit-circle parameter. The output really
lies in `ball 0 1 × sphere 0 1`, not in an ambient four-ball alone.

`ActualCapMeridianFilling.lean:12–102` normalizes both positive radii, applies that
producer, and restores the radii with exact scalar cancellations. Lines 107–126
supply the genuinely constructed separated parent disk, the SAME cap co-core,
the whole original strict base bound, and the exact normal boundary criterion.
The only public terminal inputs are original `sign`, `k : Fin n`, and `q`.
There is no desired filling/winding/framing/Whitehead/isotopy premise. The output
is `C(UnitDisk, OpenFreeFace n)` and its complete boundary is exactly the SAME
`capCoCore sign k q`. The original cap's own embedding implies the boundary is
not a fabricated constant curve. Lines 129–134 specialize at n=1, k=0, q=0 for
arbitrary Bool, genuinely covering BOTH signs; this is not the vacuous n=0 case.

## Scope

This is the actual normal-meridian disk and entire free-face embedding for the
existing finite cap. It does not already name a nullhomotopy of the WHOLE solid torus inclusion, identify a Whitehead pattern/preferred smooth framing, provide
Cantor design/threading disks, prove controlled reembedding or Thm5.1,
shrinkability, Casson standardness, DET, or the Poincare theorem. A retained
attaching longitude and the cap normal circle are kept distinct throughout.
The frozen SOURCE_FREEZE/TARGET pre-gate status text is historical; the actual
frozen author and new independent gate records establish their precise status.
