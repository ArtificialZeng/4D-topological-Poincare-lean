# Actual one-kink global detector: both signs

Status: AUTHOR_COMPILED_NEW69_STD3. Human expert NOT_REVIEWED; independent
semantic acceptance PENDING. The previous four mathematical modules and their
110-declaration checkpoint remain unchanged and were not rebuilt or re-audited.

The new actual producer is

```
Poincare4D.PreferredFramingTraceObligation.wholeDetector (s : Bool) :
  C(Exterior (oneSign s), Circle).
```

Its domain is exactly the existing actual original finite-kink physical
boundary with the original outer attaching core deleted, with kink count one.
Both signs are handled. No detector, compatibility, preferred-framing, oriented
manifold, or quotient-descent certificate is an input.

`ActualDetectorPortCompatibilityProof.lean` proves
`actual_detector_port_compatibility s : ActualDetectorPortCompatibility s`.
This is VALUE equality of `localDetector` and `outsideDetector` at EVERY point
of BOTH full port tori `sphere 0 portRadius × sphere 0 normalRadius`. It is not
the old equality of the geometric seam maps.

The proof reads the actual physical coordinates at each port, derives local
clock values zero and one, proves the signed phase/conjugation identities, and
computes the actual bridge values as `2+z` and `-2+z`. Those phases are exactly
the opposite-port base factors in the outside formula. Commutative circle
group algebra then proves full-rim compatibility, for both plumbing signs.
The frozen candidate formulas were not changed or weakened.

`ActualWholeDetector.lean` proves actual descent. It defines the two closed
subsets of `Exterior (oneSign s)` by inverse images of the original outside
and local quotient-inclusion ranges. Original closed embeddings give continuous
inverse coordinate reads; actual boundary membership gives the local boundary
read. The original quotient representative equations recover every overlap as
one of the actual full port rims. The just-proved VALUE compatibility therefore
holds on every overlap. The two closed pieces cover the whole actual exterior,
so finite closed-cover gluing constructs `wholeDetector s`.

The direct consumer theorems retain every point of both pieces:

```
wholeDetector_outside s p :
  wholeDetector s (outsideToExterior (oneSign s) p) = outsideDetector s p

wholeDetector_local s q :
  wholeDetector s (localToExterior s q) = localDetector s q

actual_whole_detector_exists s : ActualWholeDetectorQuestion s
```

The last theorem supplies the previously OPEN exact actual-space question
without adding it as a hypothesis. The restriction theorems give the explicit
outside meridian-phase formula to the next consumer.

Official Lean 4.35.0, commit
`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, compiles the exact current new
sources: `ActualDetectorPortCompatibilityProof-003` and
`ActualWholeDetector-002`, both exit 0, empty logs.
`AuditDetectorDescent-001` audits ONLY the two newly owned mathematical modules:
27 + 42 = 69 constants, including private/generated names, all using at most
`propext`, `Classical.choice`, `Quot.sound`; owned axioms/unsafe/partial/
implementedBy are rejected. Its explicit terminal axiom printouts also pass.
`READY_DETECTOR_DESCENT.json` binds source, receipt, log, driver and environment
hashes and confirms the old four source/receipt hashes remain unchanged.

Still NOT proved here: evaluation of the global detector on the actual based
meridian, meridian infinite order, the preferred peripheral longitude relation,
arbitrary-homeomorphism boundary invariance, the parent self-extension no-go,
raw/paper tower recognition, geometric control, or original Freedman/Poincare.
The original theorem remains NOT_COMPLETE. No Git, global state, UI/model,
imported source, old mathematical source, or old receipt operation was performed.
