# Actual regular-level arc straightening

Status **AUTHOR_COMPILED_ALL16_STD3**. The FULL requested local producer is
proved and actually compiled. Independent semantic acceptance is separate.

Terminal:
`Poincare4D.RegularLevelArcStraightening.exists_regular_level_arc_straightening`.
The exact elaborated telescope is in `build/Audit-001.log`.

For the ORIGINAL boundaryless Euclidean4 smooth T2 manifold M, smooth f:M→R
and gamma:R→M, a common t0/a with f(gamma t0)=a, and nonzero ordinary real
derivative `deriv (fun t=>f(gamma t)) t0`, the theorem internally constructs
`C : FootCoordinates M`, a genuine C∞ PartialDiffeomorph from M to
`R × EuclideanSpace R (Fin3)` with the product model. It proves:

- gamma t0 belongs to C's genuine OPEN source and C(gamma t0)=(0,0);
- EVERY y in that source has `(C y).1 = f y-a`;
- an internally selected epsilon>0, such that EVERY t in
  Ioo(t0-epsilon)(t0+epsilon) has gamma t in C.source and
  `C(gamma t)=(f(gamma t)-a,0)` for the SAME original curve.

There is no supplied chart, scalar inverse, graph, interval, implicit-function
certificate, desired coordinate law or global regularity of f assumption.

## Actual domain-controlled construction

The actual manifold derivative chain rule implies df at gamma t0 is nonzero:
if it were zero, the composite manifold derivative would vanish. Applying
the genuine canonical NormedSpace.fromTangentSpace equivalences recovers
the ordinary scalar derivative, contradicting the stated real htrans.
There is no silent identification of incompatible tangent models.

The existing genuine regular-product-coordinate IFT produces chi on an
actual open source around gamma t0, with fst chi(y)=f(y). Let h(t)=f(gamma t).
Its real derivative is nonzero at t0. Apply the existing smooth scalar IFT
ON the actual open set U=gamma-preimage(chi.source), with t0∈U. The resulting
actual OpenPartialHomeomorph psi has psi.source⊆U, psi(t)=h(t), and C∞ inverse
on its true OPEN target. Thus gamma(psi.symm(s)) really belongs to chi.source
for every s in psi.target.

Define the transverse graph g(s)=snd chi(gamma(psi.symm(s))). Its C∞-on proof
uses exactly psi.target, actual inverse smoothness and the true chi source.
It is NOT claimed globally smooth. The new `localHeightGraphShear` has
source AND target `psi.target × E3`, actual forward map `(s,z-g(s))` and
inverse `(s,z+g(s))`. Both directions are proved C∞ ON those real open sets;
its first coordinate remains s and both inverse laws are actual algebraic
identities. Its total extension outside the strip need not be smooth.

Compose chi, that genuine local shear, and the actual global height
translation `(s,z) -> (s-a,z)`. PartialDiffeomorph.trans produces the correct
open source/target restrictions and inverse smoothness. On the original
curve in psi.source, the scalar left inverse proves g(f(gamma t)) equals
its original transverse coordinate, so subtraction gives zero. A true ball
around t0 in psi.source provides the positive epsilon and the entire claimed
parameter interval. Both the chart and interval are outputs, not assumptions.

## Official compilation and complete owned audit

| Module | Successful actual receipt | All-owned declarations |
|---|---|---:|
| LocalHeightGraphShear | LocalHeightGraphShear-003 | 15 |
| RegularLevelArcStraightening | RegularLevelArcStraightening-003 | 1 |
| single combined audit | Audit-001 | **16 total** |

All final receipts are official Lean4.35 exit0 with stable source. The shear
log is empty. The main log contains only one unused T2 section-variable
warning; its log is not represented as empty. The theorem retains the exact
requested original T2 ambient telescope. No existing reference or old proof
object was rebuilt. Historical failures are retained truthfully: the real
Euclidean model import and product-model elaboration, explicit tangent-space
identification, let-function rewrite and metric-ball membership expansion.
No mathematical premise was added to repair them.

The SINGLE audit enumerates ALL owned declarations, including generated
proof constants, checks their complete transitive axiom dependencies, and
rejects owned axioms, unsafe/partial constants and implementedBy. All16 use
only propext, Classical.choice and Quot.sound. Separate local-shear and
complete-terminal axiom prints report those standard three. Counts express
audit coverage, not a number of new independent mathematical theorems.
There was no optional probe or unchanged post-audit recompilation.

COMPILATION_BINDINGS verifies current final source/environment/log/object
hashes against actual successful receipts and exact first direct-import
object resolution. It records the existing direct readonly product-IFT,
scalar-IFT, original coordinate interface and derivative source/object
provenance without claiming they were newly compiled. PROVENANCE retains
DG/Mathlib attribution. READY_FOR_COMMIT contains the complete primary
receipt and repository-relative source_files plus exact evidence bindings.

## Exact next consumer and remaining scope

This supplies a genuine local neat chart for the SAME curve's transverse
crossing of the SAME original fixed height level. No global regular arc,
whole tube, closed foot-box matching, finite-family simultaneity, relative
handle exchange, Whitney/DET, cancellation, product or Poincare completion
is asserted. Only this exclusive scope was written. The frozen top corner
83e4a923, all reference/synced sources and other-writer scopes were unchanged;
there was no Git/index/Engine action or dependency rebuild.
