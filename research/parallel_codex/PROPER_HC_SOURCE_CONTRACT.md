# Exact remaining proper h-cobordism obligations

This note records a source-contract check, not a proof or a new route.
Read against the local Freedman 1982 source and the actual reference theorem
signatures on 2026-10-17.

The actual capped W now has both proper end homotopy equivalences and proved
contractibility, SC and SCI. The round4 endpoint is conditional on compatible
smoothing of the same puncture topology and a proper product theorem with
setwise end matching. Round5 has now removed the latter matching requirement
by using topological boundary invariance and connectedness. Its two sources
and all four public declarations passed independent review in
`actual_bare_product_peer_review/`. The final conditional consumer requires
only the bare unmarked product homeomorphism as that deep theorem's output.

## What the reference Morse/handle tree supplies

`DifferentialGeometry/Topology/Cobordism/HCobordism.lean` proves
`hcobordism_strip` with `6 <= n`, a boundaryless ambient model, a compact
Morse strip, and an ambient **diffeomorphism** as conclusion. Its middle-handle
consumer `Morse/Handle/MiddleHandles.lean` recursively alters smooth Morse
functions, again concluding a diffeomorphism. It cannot simply consume a
topological Whitney disk in dimension five: both the dimension premise and
the category of the output have to be addressed. No dimension weakening or
smoothness of a topological replacement has been justified.

Freedman printed pp.438-439 instead threads topological 2-handles through
six-stage Whitney towers using Theorems 5.1 and 1.1, then uses a topological
ambient isotopy and topological Morse cancellation. This is an actual missing
geometric interface, not a numerical substitution `6 <= n` to `5 <= n`.

## What the proper argument additionally needs

Printed pp.440-442 start from proper deformation retractions, choose a proper
Morse exhaustion with simultaneous control on W and both ends, and perform
five finite handle-exchange improvements before the four-dimensional Whitney
obstruction is addressed. Existing two-sided proper homotopy equivalences
are valid proper h-cobordism inputs. The new `proper_top_deformation`
construction retains stationarity of the actual puncture homotopy on its
chosen chart cap and transfers it to a top-fixed strong deformation
retraction of the SAME literal W. Its three sources and all four public
theorems have passed author and independent fresh verification. The subsequent
`proper_bottom_deformation` now constructs the bottom correction using a
collared radial slide and the actual inverse homotopy. Its final consumer
constructs BOTH end-fixed proper strong deformation retractions on the same
chosen literal W, with exact retraction identities. Its three complete sources
and all 18 public declarations have now passed author and independent fresh
verification in `proper_bottom_deformation_peer_review`, with zero source
diagnostics and only standard axioms. Thus both end-fixed proper deformation
inputs are discharged. The subsequent `proper_strong_end_control` construction
feeds these exact homotopies to the existing simultaneous exhaustion theorem,
retaining one choice of U and W throughout; no equality of separately chosen
existential caps is assumed. Its two sources and both public declarations now
have independent whole-source PASS in `proper_strong_end_control_peer_review`.
The second consumer adds only an explicit compatible puncture smoothing and
retains the same relative homotopies through the generic smooth refinement.

The new `proper_end_exhaustion` source constructs the simultaneous compact
tail controls on actual W. It does not supply regular level hypersurfaces.
The subsequent `proper_recognition/round6` construction now gives actual
smooth compact superlevel barriers on the SAME W, with ambient compact support,
smooth compactly supported restrictions to both full faces, and a cofinal
exhaustion retaining all five controls. Its two sources and six public
declarations passed independent fresh verification in `smooth_barriers_peer_review`.
The threshold 1/2 is not asserted regular. The frozen round-seven author result
now selects one value regular for the ambient function and both full faces,
proves exact frontier formulas and constructs both adapted ambient face charts.
Five new sources and ten previously uncached complete library sources have
author and independent fresh15/all73 PASS in `regular_ends_round7_peer_review`.
The full Sard proof received a separate semantic review. Round eight now has
author and independent fresh4/all17 PASS for the actual global frontier ChartedSpace and
IsManifold with boundary on the literal subtype topology. Native boundary is
exactly the two height slices; the inclusion is smooth with injective
differential, and compactness gives its own closed embedding/properness.
Its independent report is in `regular_frontier_round8_peer_review`.
Missing Sard caches were compiled
into an isolated output prefix; they were not treated as missing mathematics.
Reference `Manifold/RegularExhaustion.lean` has a boundaryless-model assumption;
the actual W has boundary. Reference proper Morse approximation theorems
work on a specified compact set and require its points to be interior. They
are not, by themselves, a global Morse exhaustion compatible with both ends.

The independent fresh2/all3 result in `proper_smooth_exhaustion_peer_review`
now supplies a genuinely GLOBAL nonnegative smooth proper function, first
generically for finite-dimensional Hausdorff sigma-compact smooth manifolds
with corners and then on the same actual W, with both complete end restrictions
smooth and proper. The generic proof majorizes any prescribed compact
exhaustion's rank using native smooth convex selection. Compatible puncture
smoothing is still an explicit input. This closes global smooth proper
function existence, not global Morse approximation, boundary-compatible Morse
data, compact slab corner atlases, handle calculus or product recognition.

Round nine now has independent fresh22/all128 PASS in
`proper_morse_round9_peer_review`: three new sources and nineteen complete
reference dependencies. The actual compact-interior correction allows
protected nondegenerate critical points, fixes a genuine open neighborhood
of the protected set and both entire ends, and preserves global properness.
The bad Morse locus, finite supported perturbation and Sard parameter are
constructed. This is a compact correction, not a global Morse function:
fixing the seed's end restrictions cannot repair their degeneracies.
The next producers are the stationary compact-exhaustion globalization on
boundaryless manifolds and a separate same-W boundary-compatible extension.
Neither is inferred merely from the compact correction theorem.

The boundaryless globalization is now actually proved and independently
checked in `proper_global_morse_peer_review` (one source, two public
theorems). It constructs the stationary sequence, its locally finite-stage
limit, global smoothness, all-point Morseness and properness. It also produces
a nonnegative proper Morse exhaustion without assuming an initial seed.
`proper_actual_end_morse_peer_review` then independently checks the actual
one-witness U/W consumer: both complete end functions are now smooth, proper
and Morse, within distance one of the respective restrictions of the same
seed on W. Compatible puncture smoothing remains explicit.

The same-W extension is now genuinely proved and independently accepted.
`proper_relative_global_morse` has independent fresh1/all2 PASS;
`proper_boundary_morse_seed` has independent fresh1/all7 PASS; and the actual
native vertical germ derivative has independent fresh1/all3 PASS. The final
`proper_capped_global_morse` integration has author and independent fresh2/all4
PASS, preserving ONE actual U/W/a/b/R/S/K. It constructs a global proper Morse
function with exact both-end Morse restrictions, actual product normal forms
on open whole-end neighborhoods, native noncriticality near the whole boundary,
compact sublevels and finite critical points on compact sets. No boundaryless
structure is assumed for W. Compatible puncture smoothing c/hc remains an
explicit input. The connection between its original controlled K and actual
Morse sublevels is now independently accepted in
`proper_controlled_morse_levels_peer_review` (fresh2/all5). One constructed
strictly increasing cofinal sequence is regular for g and both complete ends;
its genuine compact sublevels capture each K_n in their interiors and retain
all five controls. No chosen sequence is assumed. Native finite Morse charts
and slab handle calculus are the next producers; these sublevels do not yet
constitute a handle decomposition or product.

Finally, printed pp.450-451 glue topological product structures after the
controlled handle cancellations. No such product slabs have been constructed
for the actual W. A generic gluing lemma alone would not discharge that input.

The two deepest unresolved consumers remain actual Casson/Whitney geometry
and the resulting topological handle cancellation/product. Compatible
smoothing remains an additional independent missing theorem. None of these
is discharged by the existing module count or by the conditional endpoint.


## Actual native finite Morse charts

`proper_morse_handle_charts_peer_review` now has independent fresh6/all634
PASS: TWO new mathematical sources (seven public declarations), plus FOUR
complete reference ports with only universe binder changes (627 public
declarations). This count is compilation scope, not 634 new mathematical
steps. Thirty-nine other necessary reference modules are read-only reused
objects, not additional fresh builds.

The actual consumer preserves ONE U/W/g/ell/D/R/S/K and all five controls.
For every compact region it constructs the actual finite critical set and
native five-dimensional MorseChart records with full normal forms and
pairwise disjoint entire target neighborhoods, all in the native interior.
W is never assumed boundaryless. No chart collection is an input. Compatible
puncture smoothing remains explicit. The next producer must construct actual
handle/core attaching maps or the real sublevel crossing on this same W;
local chart records alone are not a global handle decomposition or product.

## Accepted actual complete handles and local adjunction

`proper_morse_handle_attachment` is independently accepted (fresh3/all23). Every critical point in each actual common-regular slab of the same W/g/ell has a literal closed native model handle in its interior chart, full embedded core and full attaching region, exact normal-form value, and disjoint whole images. The lower sublevel at c-handleHeight intersects the handle precisely in its attaching face. The native quotient is genuinely homeomorphic to that lower sublevel union this handle, with exact formulas on both representatives.

That union is not asserted to equal an entire higher original sublevel or the slab between the common ell levels. The next consumer must establish the full original-function slab crossing, handling the actual boundary and end behavior and any necessary complete critical-free flow. A rounded modified-function sublevel is insufficient without an explicit comparison to the original g. Compatible puncture smoothing, handle exchange/cancellation, proper product, and the original Poincare theorem are not discharged.
# Latest accepted boundary-model consumer — 2026-10-18

`proper_morse_full_slab` now has author and independent root fresh4/all23-public PASS, with all104 compiled declarations audited independently. It gives a genuine attaching quotient of the entire original linear-normal model lower sublevel plus the complete closed physical half-handle, homeomorphic to the entire original upper sublevel. The exact original lower/handle leg formulas and old bent-parameter read are verified. Normal squaring is a homeomorphism only; the old normal cylinder is merely contained in the stated larger round half-handle.

The missing next producer is compactly supported boundary-tangent transport on the actual native capped W, enabling localization and gluing of the model crossing to the whole original-g slab. The full model scaling is not fixed outside a chart, so the local-to-global step remains substantive. No proper h-cobordism product or cancellation theorem is inferred from this acceptance. Evidence: `proper_morse_full_slab_peer_review/evidence/verification.json`.

