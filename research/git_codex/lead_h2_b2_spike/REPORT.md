# B2S continuation 3 — product transition control and radius separation

Lead: Claude. Original theorem INCOMPLETE.

**Full frozen B2S4 is NOT proved.** The proposed product model's transition
control and exact critical set are proved, along with its local regular baseline
chart. The raw chart does not meet the accepted literal LocalBirth normalization;
a compiled obstruction makes that missing step precise. The product-cutoff
factory and the full normalized geometric package also remain open.

The Euclidean radius argument is proved under two named, still-open suppliers:
a normal relative filling and a supported planar source shift. This is not an
unconditional B2S5Disk proof. The exact imported/re-proved GP statements needed
are documented in B2S_GP_NEEDS.md.

## Preserved boundaries

The acceptance recorded by the lead (`AcceptH2B2Programme`, `4c37135ae0`) is kept:
all pre-existing packet sources and the accepted freeze match their previous
hashes. The five active B2SWorkerTargets were neither proved nor changed, and no
new result depends on their statements or on their proof objects. Their future
availability is not assumed to resolve the chart-normalization gap.

B2SBirthAnnulus and B2SInventoryAudit are never imported or rebuilt. The affected
relative cancellation assembly theorem and dangling radius law are excluded from
all new proof closures. No object was copied from another environment family.

## Numerical check first

`dev/num/B2S_product_check.py` was run before the formal slope work, then repeated
with the final denominator-16 parameter choice. Initial script/results are
archived beside the current files. The deterministic test samples 100,000 points
(seed 35116). The cutoff is a C2 quintic diagnostic, NOT a C∞ construction or
proof certificate; no Lean theorem depends on the numerical results.

Current diagnostic: a=0.1, R=0.01, c=2, s0=s1=0.00003125. The certified algebraic
expressions evaluate numerically to axial lower bound 0.02971875 and transverse
lower bound 0.0175. Sampled minima are about 0.02996972 and 0.02000030; gradients
vanish at the two model points. Exact data are in dev/num/B2S_product_results.json.

## What is actually proved for the product model

- B2SBirthSlopeX: axial lower bound and positivity from the stated smallness
  inequality; explicit common positive parameter
  `min(a²/(16(1+2c)), R²/(16ac))`.
- B2SBirthSlopeT: transverse error norm, lower bound, strict positivity and the
  second smallness inequality for those parameters.
- B2SBirthProduct: the fixed transverse quadratic Q, its actual derivative and
  exact dual norm `2*norm(y)`; explicit smooth cutoff data, not its existence.
- B2SBirthProductDeriv: actual Frechet derivative of F, its criticality iff the
  two derivative components vanish, C∞ smoothness, core identity and compact
  exterior equality with the positive baseline.
- B2SBirthNoCrit: the ACTUAL critical set is exactly `(r,0),(-r,0)` when s1=3r²,
  with all transition regions ruled out by the two slope bounds.
- B2SBirth: chooses the explicit parameters and r=sqrt(s1/3), proves r<a and
  constructs the supported smooth height with that exact critical set,
  conditional on supplied ProductCutoffs.
- B2SBirthChart: the baseline is a local C∞ coordinate with a smooth inverse at
  every point. It also proves the exact frozen-normalization obstruction below.

This is a model on `BirthSpace = ℝ × EuclideanSpace ℝ (Fin 4)`. Compact support
means the actual box `[-2a,2a] × closedBall(0,2R)`, outside which F equals its
positive baseline. It is not asserted to equal the original coordinate x0 there.
No new theorem claims `B2S4`, `Nonempty (LocalBirth V)` or the global H2 consumer.

## Exact obstruction and stop for the frozen producer

My accepted freeze fixes the literal formula
`h=x0+bump*(birth(3r²)-x0)` and bump=1 near the WHOLE connecting segment.
`LocalBirth.positive_value` therefore proves `h(axis r)=-2r³`.

The proposed chart `(h0(x),x')` sends the product model's positive critical point
to coordinate `z=r³+s0*r` while retaining critical value -2r³. For r>0, s0>0 and
r²+s0<1, z<r. `frozen_birth_chart_obstruction` proves that a LocalBirth having a
critical point at axis(z) with that value is impossible: its exact critical-locus
and positive-value fields force incompatible radii/cubes.

This does NOT disprove B2S4 or exclude all further coordinate changes. It proves
that a raw pullback by this particular baseline chart cannot silently discharge
the accepted normalization. A further compatible normalization/gluing must keep
the literal cubic on a neighbourhood of the whole segment, give the coordinate
height outside compact support, and supply a single smooth [0,1]-valued bump in
the frozen formula. That theorem is OPEN. The new producer is explicitly only
the product-relative result. No freeze was changed to make it count as B2S4.

Also open: construction of ProductCutoffs from explicit smooth profiles (new
helper targets), and the normalized nondegeneracy/index/unique-orbit package.
The old five worker results are not replaced by locally asserted proofs.
Birth work stops at this recorded semantic interface gap; no compiler-strike
failure or hidden axiom was used to cross it.

## Euclidean disk core

`exists_small_separating_center` proves arbitrary small-center separation of
finitely many unequal complex pairs. Equal distances to c(t)=t+i*t² give a
nonzero degree-at-most-two real polynomial; the finite union of its root sets
cannot exhaust a small interval. This CREATES different radii, and is distinct
from the active worker's finite-gap stability target.

`B2SDiskReparam` constructs the actual frozen RadialDisk from a supplied normal
filling and a source diffeomorphism separating its double-pair radii. It proves
immersion by the actual manifold derivative chain rule and preserves boundary
values and the disk image. `B2SDiskAssembly` obtains the reparametrization from
an explicit supported planar source-shift supplier: only interior-interior pairs
need the center choice; boundary pairs are handled using boundary injectivity.
`euclidean_radial_of_suppliers` completes the Euclidean output under BOTH named
supplier hypotheses.

Those hypotheses are `EuclideanNormalFillingInput` and `FiniteSourceShiftInput`.
Neither is proved or declared as an axiom. B2S_GP_NEEDS.md gives full source
signatures for the three requested GPL statements and explains why already
immersed/normal inputs and target-space isotopies do not themselves create the
required normal filling. No source family or object was copied or imported.

## New helper candidates and audit

B2SWorkerTargets2.lean compiles SIX new exact Prop targets: smooth-transition
derivative control, axial/transverse profiles, small product support, global
baseline bijectivity and a uniform diagonal gap. No helper theorem is claimed.
The four analytic/inverse candidates have estimated 40–70-line proofs; the
compactness plumbing targets may be shorter. Exact Props, dependencies and hints
are in PROOF_DAG.md. B2S_WORKER2_FREEZE.sha256 pins the new statement file.
No worker is dispatched and no old assigned target is duplicated.

B2SAudit2-001 exits 0: 11 mathematical modules, ALL 215 owned/private/generated
declarations, closure of 38,067 constants, only propext/Quot.sound/Classical.choice.
It throws on unknowns, disallowed owned declarations, unsafe/partial dependencies,
nonstandard axioms, missing modules, wrong Prop-valued target kinds, excluded
imports, the affected radius/assembly constants, or active-worker target constants
in a new closure. Thus the new results need neither the excluded module nor any
unstaged worker proof. The audit itself adds no mathematical result.

## Receipts and disposition

TWELVE new official builds, all first attempts, all exit 0:
B2SBirthSlopeX, B2SBirthSlopeT, B2SBirthProduct, B2SBirthProductDeriv,
B2SBirthNoCrit, B2SBirthChart, B2SBirth, B2SDiskCenters, B2SDiskReparam,
B2SDiskAssembly, B2SWorkerTargets2, B2SAudit2.
Every official build followed a successful probe of its current source. No
watchdog kill; the 240-second / 8-GiB wrapper caps were retained. All new modules
are at most 101 lines, below the 300-line limit. Older per-module caps were not
used or reset.

B2S-CONTINUATION3-VERIFICATION.json records receipts, source/snapshot matches,
unchanged accepted sources/freeze, no forbidden declaration hits and the unchanged
environment hash. FILES.sha256 pins the current packet and evidence. All writes
are inside this scope; no network, agents, installs, Git state change, environment
edit or foreign write. The opening combined read used a token cap rather than
a byte cap; later outputs were shortened. Historical reports/DAG are retained.
