# Actual compactly supported foot source-circle cutoff

Task: CX-ACTUAL-FOOT-SOURCE-CIRCLE-CUTOFF.

The frozen target is proved. Inputs are the SAME literal CollarBundle B, existing
full-foot FootProductIsotopy P, existing all-time annular control A, and an OPEN
source caller W containing the WHOLE actual sphere B.center B.P.plumbing.radius.
No whole-foot residual-tube containment or successful finite source-room choice
is an input. The caller W remains an explicit input supplied by the separate
source-room author.

Raw FootSourceCircleCutoffTarget compiled successfully with zero warnings/std3;
exact-scope freeze `4da3cded8` preceded the producer source.

## Actual proved cutoff

`produce_foot_source_circle_cutoff` and exact raw-type theorem
`footSourceCircleCutoffTarget_holds` supply a concrete smooth chi : Complex -> Real
with all of the following:

* global values in [0,1];
* COMPACT closed topological support contained in W intersect the actual
  sourceAnnulus B.center B.P.plumbing.radius A.width;
* support contained in P.base AND original residual source base B.T.base;
* positive innerWidth STRICTLY below A.width and the selected original
  collar.room.eps;
* chi=1 on the ENTIRE CLOSED metric innerWidth-thickening of the actual sphere;
* chi=1 at EVERY literal old radial point
  B.center+(B.P.plumbing.radius+cut)*(u:Complex), for every Circle parameter u
  and EVERY cut in the CLOSED interval [-innerWidth,innerWidth].

All center/radius/circle/cut parameters remain literal. Both radial boundary
levels are included.

## Actual compact-set smooth construction

The actual source sphere is compact. Positive A.width puts it inside the actual
open A-annulus, and hCircleW puts it in W. Locally compact regular separation gives
an open set G containing the circle, with COMPACT closure contained in
W intersect A-annulus. Compactness then supplies a positive CLOSED circle
thickening contained in G. Explicit min/half cuts give innerWidth below both
A.width and old selected collar.eps.

Existing Mathlib `exists_contDiff_support_eq_eq_one_iff` supplies a globally
smooth function with support EXACTLY G, values in [0,1], and equal to one on the
closed inner circle thickening. Therefore tsupport chi=closure G is COMPACT and
inside the caller/actual annular room. This uses the existing smooth Urysohn
machinery rather than reconstructing it. The exact old collar radial-distance
identity proves every stated radial point lies in the closed thickening.

## Derived old residual support inclusion

For every source z in the actual A-annulus, (z,0) lies in A's actual annular
product because A.radius>0. A.source_subset puts (z,0) in P's source product.
A.old_domain at time ZERO puts kIsotopy(0,(z,0)) in the old residual product.
Rewriting by the actual P.start identity yields z in B.T.base. This proves old
support inclusion from the actual annular certificate and endpoint; it never
assumes that the whole old full foot lies in the residual tube. P.base inclusion
comes directly from A.source_subset. The cutoff support uses these derived
inclusions pointwise.

## Validation and remaining scope

See VERIFICATION.json and final AuditFootSourceCircleCutoff receipt. Every owned
and generated/private declaration is checked for only standard
propext/Classical.choice/Quot.sound and absence of unsafe/partial/implementedBy or
new unproved axioms. Actual supplier closure explicitly requires A.source_subset,
A.old_domain, P.start, actual compact circle, old radial-distance/sphere lemmas,
Mathlib smooth Urysohn, compact open separation and closed thickening suppliers.
The producer type is literally the frozen raw target constant.

Official Lean4.35 with the current root environment copied at freeze; only own
unique object directory prefixed, original provider order/aliases preserved.
No new peer dependency addition was needed. Source-binding checks final owned
source/snapshot/env/wrapper/log/object hashes, frozen target bytes, and the
actual effective imported annular target/core objects and sources against proof
commit 7c5f5dd60. No inherited source or other author scope is modified.

Core-001 failed on an unapplied lambda rewrite and an explicit smooth-order
notation; its exact failed source/log/receipt remain preserved. Core-002 corrects
both and compiles with zero warnings/std3; failed elaboration is not counted as a
proof.

Remaining: separate author's actual finite/disjoint open caller W supply and
root's supported K-family/global embedding/common-radius consumers. This result
supplies actual chi to the already compiled global cutoff-family result; it does
not claim those further embedding conclusions or original theorem completion.
Independent semantic review remains pending.
