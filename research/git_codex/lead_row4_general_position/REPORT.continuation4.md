# GPL continuation 4 report — 2026-11-16

Claude leads. The exact frozen goal is now author-proved:

`diskTransversalityTarget_holds : diskTransversalityTarget`

GPLDisk-001 exit 0. No extra hypothesis, frozen statement change, new axiom,
or edit of an earlier exit-0 module was made. All five frozen GPL targets
now have proofs. Original native row-4 consumers and the original theorem
remain INCOMPLETE; this report does not claim a new lead acceptance gate.

## Checked definitions and route

The construction supplies SmallIsotopy literally: one compact K, both jointly
smooth families, identity for every t≤0, stationarity for t≥1, fixation outside
K in both directions, and strict all-time forward/inverse ε displacement.
K is disjoint from F. Its open complement is the fixed neighbourhood required
by FixesNear. SheetTransverse is the unchanged nonzero real determinant of
the SAME derivative coprod; no replacement notion of transversality is used.
NormalOnDisk and all the original smoothness, immersion, boundary and prepared
neighbourhood hypotheses stay verbatim in the target. The extra rank/normal
hypotheses are not needed by the perturbation argument; they were not removed
from its exact frozen type. Fixing a neighbourhood of F automatically fixes
the required disk-boundary image contained in F.

PLAN4.md was absent locally on restart. It now records the checked proof route.
The proposed C¹-stability/positive-minimum step can be bypassed by applying
localized equal-dimension Sard directly to the cutoff-normalized difference.
Thus no GPLStable module or quantitative stability constant is assumed,
claimed proved, or left as an obligation of this proof. No clause of the
frozen target was found false or in need of correction.

## 1. Relative bump — GPLBump

Set A=(f '' disk)\U, where U is the given prepared open neighbourhood of F.
A is compact and disjoint from closed F. Native Mathlib compact/open separation
gives an open V with A⊆V, compact closure(V)⊆Fᶜ. Smooth Urysohn gives a smooth
0≤ψ≤1, equal to 1 on A, with support exactly V. Hence tsupport ψ=closure(V)
is compact and disjoint F. This is `exists_relative_cutoff`. It supplies
`ActualSupportedTranslation.Cutoff ψ A Fᶜ` and the literal support-disjointness.
The proof needs ψ=1 on A, not equality on a larger neighbourhood of A. It does
fix a whole neighbourhood of F since its closed support is disjoint F.

## 2. Transition values — GPLDiskRegular

Put β(z)=ψ(f(z)), f_v(z)=f(z)+β(z)•v, and

`Q(z,w) = β(z)⁻¹ • (g(w)−f(z))`.

`exists_small_regular_on` applies Mathlib's equal-dimension Jacobian/Sard
theorem to the critical set INSIDE the differentiability locus Ω={β≠0}.
It gives an arbitrarily small v which is regular at every preimage in Ω.
Q is not assumed smooth across β=0; no such extension is required or used.
The critical image is Haar-null, while every positive-radius ball has positive
Haar measure. The canonical basis Haar measure is the same chartHaar used in
accepted GPLRegular.

At an incidence f_v(z)=g(w) with β(z)≠0, Q(z,w)=v. Differentiating
β•Q=g−f gives the exact operator identity

`D(g−f_v) = β(z) • DQ`.

The complete identity is proved in `cutoff_difference_derivative`. Since
β(z)≠0 and DQ is invertible, D(g−f_v) is injective. The change of variables
(u,w)↦(−u,w) relates this derivative to the sheet-derivative coprod, giving
`SheetTransverse f_v g z w`. The sign change affects no rank assertion.
The equivalence is `sheetTransverse_iff_difference_det`.

At β(z)=0, nonnegativity implies Dβ(z)=0 by Fermat's theorem at a local minimum.
Thus f_v(z)=f(z) and Df_v(z)=Df(z), formally
`movedSheet_derivative_at_zero`. Since ψ=1 on A, β(z)=0 implies f(z)∈U for
z∈disk. The ORIGINAL prepared-neighbourhood hypothesis supplies the required
transversality there. No quantitative C¹-closeness estimate is needed.

`exists_small_cutoff_transverse` combines these two cases on arbitrary
specified parameter sets. It has no assumed successful perturbation or
positive stability margin, and treats every transition value 0<β<1 by Sard.

## 3. Ambient isotopy and finiteness — GPLDisk

Accepted GPLSupported supplies the genuine ambient family
`H(t,x)=x+ψ(x)•(smoothTransition(t)•v)`. A global Lipschitz constant L for ψ
is supplied by smoothness and compact support. Choose the regular vector with
`norm(v)<min ε (1/(L+1))`; this meets the accepted explicit invertibility bound.
The terminal composition H(1)∘f is IDENTICALLY f_v on the whole parameter plane.

Take K=tsupport ψ. Accepted `fixed_off_bump` and native_supported_isotopy give
the literal SmallIsotopy H K ε. K∩F=∅ and F⊆Kᶜ; Kᶜ is the open neighbourhood
fixed at every real time, in both directions.

The difference g(w)−f_v(z) is globally C¹. Every zero on disk×disk has nonzero
derivative determinant, by the proven sheet/difference equivalence.
Accepted `finite_regular_fiber` applies on this compact parameter product.
Its proof isolates fiber points by the inverse function theorem and uses
compactness plus discreteness. The resulting finite set contains ALL
parameter pairs from the exact target, including boundary pairs. No finite
incidence enumeration or intersection count was assumed.

## Original consumers and residual work

The coordinate relative disk existence layer is now available alongside the
accepted supported arc/based-loop results. PROOF_DAG.md maps them to A9.4, B4a,
B4b, B8c, B9 and B10/B10′. No whole native row-4 leaf is claimed closed.
Original chart-piece producers, continuous-to-smooth/immersed filling disks,
finite-cover compatibility, actual R34 records, Whitney boundary-normal and
framing inputs, paired cap/sign/group labels, Norman moves, negligibility and
the original row-4 assembly remain separate original obligations.

## Self-contained weaker-prover bridge (40–70 lines estimated)

This is an exact suggested bounded lemma, NOT an additional assumption of
GPLDisk and NOT claimed proved here. It would turn native finite incidence
data into the original R34 enumeration record:

```lean
open Poincare4D.Thm51Rows34.R2

theorem finiteIntersections_of_finite_incidence
    {X A B : Type*} [TopologicalSpace X]
    [TopologicalSpace A] [TopologicalSpace B]
    {M : IntersectionAmbient X} {f : C(A, X)} {g : C(B, X)}
    (F : ImmersedSurface M f) (G : ImmersedSurface M g)
    (hfin : {p : A × B | f p.1 = g p.2}.Finite)
    (htr : ∀ a b, f a = g b → TransverseAt F G a b) :
    Nonempty (FiniteIntersections F G)
```

Hints: let S be the subtype of the finite incidence set; give S its Fintype
from hfin, and use an equivalence S≃Fin(Fintype.card S). The inverse enumerates
the first/second coordinates. Apply htr to each subtype property. For complete,
map (a,b) with its incidence proof into Fin; uniqueness is injectivity of the
equivalence plus subtype extensionality. Empty incidence sets need no separate
assumption. This is finite-type/enumeration work, with no new geometry.
No weaker prover or agent was launched and no new allocation was made.

## Boundaries and provenance

All new Lean is in GPLBump, GPLDiskRegular, GPLDisk and GPLAudit3.
All earlier exit-0 Lean sources and their objects are unchanged. The original
GPLStatements and STATEMENT_FREEZE.sha256 are unchanged. No GP-b imports,
object copies, environment edits, dependency rebuilds, network, agents, Git
mutations or writes outside the authorized directory. All Lean execution used
the supplied probe/build wrappers under the original 240-second/8-GiB caps.
The native cutoff, Jacobian, Fermat, inverse/implicit-function and compact-fiber
results are reused with their explicit hypotheses. This is proof engineering
over known Mathlib/project mathematics, not a mathematical novelty claim.

REPORT.initial.md and REPORT.continuation3.md preserve the earlier reports.
The earlier OPEN status for the frozen disk statement is superseded here.

## Verification

| New module | Official receipt | Exit | Failed official attempts |
|---|---|---|---|
| GPLBump | build/GPLBump-001.json | 0 | 0 |
| GPLDiskRegular | build/GPLDiskRegular-001.json | 0 | 0 |
| GPLDisk | build/GPLDisk-001.json | 0 | 0 |
| GPLAudit3 | build/GPLAudit3-001.json | 0 | 0 |

Successful probes preceded the official builds: 026 (bump), 030 (normalized
regularity), 032 (exact target) and 033 (audit). Earlier probe failures were
Lean API/elaboration fixes and spent no official strikes; a deprecated name
was removed before the official regularity build. All official logs are
warning-free, with no watchdog kills. All new modules are now immutable.

GPLAudit3 kernel-checks ALL FIVE exact frozen target types. It follows every
owned declaration in GPLStatements, GPLAvoidance, GPLSanity, accepted
GPLRegular, accepted GPLSupported, GPLSupportedSanity, GPLBump, GPLDiskRegular
and GPLDisk, including generated/private names. It traverses types, opaque
proof values, constructors and recursor rules; rejects owned axioms, forbidden
safety modes and implementation overrides; throws on a nonstandard axiom or
unknown closure constant; and rejects forbidden GP-b modules in the full
import header. Result: **101 owned declarations**, **49,981 closure constants**,
only **propext, Quot.sound, Classical.choice**. This is an author kernel/closure
audit, not independent semantic acceptance by the lead.

VERIFICATION3.json checks current source, snapshots, receipts, log hashes and
object hashes for all four new modules. It verifies every earlier exit-0
source/object recorded by both preceding manifests unchanged, including the
lead-accepted modules. Statement freeze, environment and wrappers match the
original hashes. New source sizes: GPLBump 28, GPLDiskRegular 162, GPLDisk 78,
GPLAudit3 84 lines; total 352 including the audit, 268 in proof modules.
The exact target proof itself is a single 78-line module.

Continuation-4 goal and local deliverables are complete, ready for the lead's
review. No work remains running. The native original row-4 applications and
the original theorem remain incomplete as detailed above.
