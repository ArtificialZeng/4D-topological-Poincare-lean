# Exact public DS005 semantic review

Verdict: PASS for the four exact source versions in SOURCE_CAPTURE.json.
This reviewer is a nonauthor of these DeepSeek proofs, but authored their
ContractibleEnclosingCore dependency. That dependency is consumed from the
distinct independent core peer's frozen objects and review, not counted as
this reviewer's independent review of their own proof. This is an internal
scoped review, not native Claude/opposite-owner acceptance or a full-library
semantic review.

## Public statement and original data

DS005.lean:21 proves
DSCellEngulfing.exists_contractible_cell_engulfing_retaining_compact.
Its only assumptions are the exact DS005 contract: the original metric,
E4-charted, contractible M; original open embeddings u and j; the original
compact B contained in range u; the original finite K with face-card≤2.
No hconn, hnewman, expected H, fitted core, global smooth atlas, or global
PL atlas is an input. The native printed signature confirms this.

Assembly.lean:54 obtains C using the independently reviewed enclosing-core
theorem at n=4,p=1. It retains its actual inclusions B⊆C⊆range u and actual
complement connectivity. Its call to the protected producer uses the same
u,j,K, hCcompact.isClosed, hu.isOpen_range and actual 1+3≤4. The resulting
H fixes B because it fixes C, engulfs the ORIGINAL j''K.space into
H''range u, and has compact moved closure. Neither inclusion direction nor
the protected set is weakened. The first internal assembly theorem remains
conditional and has an unused compactness argument hB; the unconditional
public result uses the second internal theorem and discharges its premise.

DS005.lean:33 supplies hnewman C by the actual proven reference theorem
relative_newman_at (Cᶜ : Set M) 4 1 2. This is a proof invocation, not a
postulated certificate. The uniform-for-all-C local function is legitimate:
relative_newman_at needs only the inherited subtype MetricSpace. Its
relativeNewmanAt definition quantifies over actual NewmanProblem data;
those problems retain codimension, connectivity, finite complexes, and
adapted local charts. Its all-natural-number signature does not erase
the codimension premise inside NewmanProblem.

For the protected theorem's use, C is closed. ProtectedPolyhedron.lean:110
sets O to the actual open complement Cᶜ and obtains its ChartedSpace from
the open-subset instance on the SAME subtype. The metric and topology are
unchanged; no mismatch with the core's connectivity is introduced. Its
fixed subcomplex D equals the target D, so hfix restores the original j
map on the polyhedral portion; the reference's last lines explicitly
recover the original entire j''K.space. This is why an auxiliary refinement
does not weaken the public result to a perturbed target.

## Actual nonvacuity, including the full one-edge complex

Calibration.lean defines E4 with its usual norm, e0 as the first unit vector,
u as the canonical unit-ball homeomorphism followed by inclusion, and
B={0}. It proves range u = ball 0 1 and B compact inside that range.
The original 2e0 and 3e0 are distinct, and 2e0 is outside the old cell.

stdEdge at line130 contains EVERY nonempty subset of Fin 2, including
{0,1}, not just singleton faces. Mapping by spine = [2e0,3e0] therefore
contains the actual two-vertex edge and both vertices. spine_injective
and affineIndependent_pair_of_ne rule out a collapsed edge. The pinned
Mathlib ofAffineIndependent construction keeps precisely those abstract
faces; its geometric space is the union of their convex hulls. Consequently
this is a genuine finite 1-simplex with segment [2e0,3e0], not an empty
complex or two isolated 0-simplices. This source-level conclusion is not
represented as a new named theorem added to the author source.

The source proves faces finite and face-card≤2. It proves 2e0 belongs to
edgeComplex.space and lies outside range u. Therefore any H satisfying
the SAME engulfing inclusion cannot be the identity: under H=id the
inclusion would force 2e0 into the original unit ball. This argument does
not require an unproved stronger assertion about every point of the edge.

Concrete.lean:17 actually applies the unconditional public producer to
these data, M=E4, j=id, B={0}, and edgeComplex. It returns a single H with
all three DS005 conclusions AND H≠id. The previous conditional
calibration test is thus consumed by an actual existence proof. It is not
an identity-satisfied replacement.

## Bounds and source-comment qualifications

No whole proper ray, tube normal form, prescribed path straightening,
corridor-relative support, infinite assembly, or Poincare result is proved
here. Compact support is not support in an arbitrary specified open set.
The new TubeBridge source is expressly excluded. Its distinct consumer
limitations are recorded in readiness_updates/02-consumer-analysis.

The unchanged source comments “environment-blocked,” “part 1,” “next
commit,” and “pending-audit Newman object” describe earlier development
states. They do not alter the final checked declarations. Sources were
not edited merely to update those comments. The actual dependencies and
four source versions are pinned by this review's evidence.
