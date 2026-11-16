# Continuation 6 report -- PARTIAL; exact global theorem remains OPEN

2026-11-16. Claude leads. AcceptGPLGlobalPartial (ff424d54dc, supplied by the
lead) accepted the global specification and prior components. No prior exit-0
module, object or frozen file was edited. No original row-4 leaf is closed.

## Results versus the requested goal

The exact globalDiskTransversalityTarget_holds theorem was NOT completed.
G1 chart pasting and G2 native immersion transport now have concrete proofs.
G3 now has smooth-extension and uniform local-C1 parameter suppliers. The
application of those suppliers to the actual finite Problem pieces and the
G4 finite induction remain open. No successful local-improvement producer was
assumed, and no wrapper is represented as a proof of the global theorem.

## GPLPaste -- actual ambient pasting

exists_chart_extension restricts an actual Euclidean homeomorphism fixing the
complement of compact K to the target of an arbitrary ambient chart. It derives
preservation of that target, then applies the existing compatible generic
DifferentialGeometry.Topology.exists_homeomorph_extension_of_isOpenEmbedding
through the inverse-chart open embedding. It returns the actual homeomorphism
of the SAME ambient, forward/inverse chart markings, fixation in both directions
off the transported compact K, and support containment in the chart source.
The generic supplier handles arbitrary open embedded chart domains; it is not
the quotient-specific kinky-handle extension. No object was copied/rebuilt.

Probe 065 inspected the loaded generic supplier's direct proof dependencies:
its base continuity gluing uses Mathlib ContinuousOn.union_of_isOpen. The
joint-family proof written here uses the open cover consisting of chart source
and complement of the CLOSED transported compact support. It applies
continuous_iff_continuousAt and ContinuousAt.congr_of_eventuallyEq locally.
This is the requested explicit open-cover gluing, in both directions.

transition_smooth_at derives local smoothness of original atlas transitions.
smooth_of_chart_marking proves joint smoothness in EVERY pair of original R34
charts: compose transition maps and the local family inside the chart, and use
a neighbourhood where the map is identity outside the closed support. The
inverse is handled too. exists_pasted_family constructs a PastedFamily with
joint continuity, both chartwise smooth families, literal support, native
regular-locus preservation and both markings. Identity and equality of local
maps transport to the ambient maps, supplying time endpoints and stationarity.
PastedFamily.symm supplies the inverse construction on the SAME support.

The frozen ChartSmall asks for SOME finite-atlas chart containing both endpoints
of each moved point, not smallness in every other chart. For one pasted family,
PastedFamily.chart_small uses its own chart; its inverse is obtained by applying
the same lemma to PastedFamily.symm. chart_inverse_modulus is uniform continuity
of the inverse chart on the fixed compact coordinate support, giving a positive
local-coordinate tolerance for any requested ambient metric tolerance. The
homeomorphism preserves that compact support because it fixes the complement.
This provides the one-move smallness ingredients. The uniform finite-atlas
constant for a composition of moves is not yet proved; its exact helper is below.
No false claim of uniform control across arbitrary chart edges is made.

## GPLTransport -- native immersion is derived

smooth_chart_slice restricts the joint atlas smoothness to a fixed time.
chart_left_inverse proves that the coordinate expressions of a homeomorphism
and its inverse are local inverses. The bounded rank lemma from the preceding
report is now proved: differentiate a local left-inverse identity to obtain
injectivity of the derivative after composition.

transport_immersion constructs an ACTUAL ImmersedSurface M (moved k f) and proves
its source is EXACTLY the old source. The inputs are the ambient joint smooth
families, their inverse, an actual native homeomorphism with commuting marking,
and regular-locus preservation (provided by pasting). These are not a desired
new immersion. For each regular source point the new native sheet coordinates
are eventually the old coordinates composed with the ambient chart expression.
Smoothness and injective derivative follow by chain rules and the local inverse.
The fixed g is unchanged. No chart system or carrier is replaced.

## GPLCarrier -- actual joint native lift

Geometry.ambient_t2 derives Hausdorffness from the stored metric's exact
topological compatibility, so the pasting theorem's T2 assumption is supplied
by the frozen Geometry. exists_joint_native_lift derives native homeomorphisms
from support inside range(into), then proves forward/inverse JOINT continuity
using the embedding's induced topology and commuting marking. This closes the
joint-lift issue left by the one-move lift in continuation 5. Native temporal
identity/equality follow from the original embedding's injectivity.

## GPLUpdate -- genuine generic update suppliers

extend_near_compact takes a chart expression smooth on an open neighbourhood
of a compact piece and constructs a global smooth function equal on neighbourhoods
of ALL points of that piece. Smooth Urysohn and compact/open separation give a
cutoff equal to one near the piece, supported inside the open domain. Outside
its closed support the product is identically zero locally, even if the old
total expression was arbitrary outside its smooth domain.

uniform_parameter_neighbourhood uses Mathlib generalized_tube_lemma on the
compact zero-parameter fibre. uniform_c1_near_zero then applies it to ACTUAL
map values and partial derivatives in the source variable of a jointly smooth
family. Partial derivative continuity is derived from the full derivative and
the linear inclusion in the second factor; it is not a desired error bound
assumed as input.

uniform_c1_local requires smoothness ONLY on an open neighbourhood of
{0} x K. It first extends the jointly smooth expression near that compact
fibre, uses a second tube for the neighbourhood of equality, and transfers
actual slice derivatives by eventual equality. This gives one positive vector
radius controlling both value and first-derivative errors uniformly on K.
It is directly suited to chart transitions, which are smooth only on overlaps.

These lemmas do not yet instantiate/update every field of the frozen Piece and
Window for the current moved surface. That geometric integration is OPEN.

## Accepted incidence bridge: import probe and authorized fallback

Probe 046 reported unknown module prefix FiniteIncidence; its accepted object
is not in this scope's unchanged search path. No path or object was changed.
The current continuation explicitly allowed a one-line local restatement in
that case. GPLIncidence.finiteIncidence_native is a ONE-PHYSICAL-LINE proof
restating the accepted DS-LEAD-006 finite enumeration argument, with exactly
the same ordinary finite-set and native TransverseAt inputs. It is recompiled
here and included in the throwing audit. It is not a new mathematical result.
An alias to the unavailable declaration could not typecheck, so this fallback
is source-level, not an imported alias. The original DeepSeek source is untouched.

## Exact remaining work

The next essential step is a native LOCAL IMPROVEMENT for the actual Problem
pieces: refine compact source windows into small closed parameter disks,
represent every relevant fixed-surface branch in the SAME ambient chart,
select one small vector working for all those branches, paste/lift it, and
instantiate uniform_c1_local below every earlier c1_sheet_stability budget.
Updated coordinate extensions must agree with the actual moved map, on open
parameter neighbourhoods whose compact interiors still cover the window.
The compatible chart/source and support-region margins must be proved.

There is also a precise local-call issue: the frozen chart DISK target assumes
that the entire artificial parameter-disk boundary maps into its protected F.
An arbitrary refinement disk need not have an already transverse boundary.
Adding that boundary to F without proving preparation would be invalid. The
accepted underlying GPLDiskRegular.exists_small_cutoff_transverse works on
arbitrary specified parameter sets and has no boundary-image premise; it can
be used directly for these local patches, or their boundaries must first be
prepared. No new boundary-preparation hypothesis may be silently added to the
frozen GLOBAL target. This has not yet been integrated into the native step.

After that, the finite induction must compose actual moves and native tracks,
keep a single compact support disjoint from the protected set, and satisfy
all-time metric and existential chart smallness. Final native transversality
still needs compact isolated incidence finiteness and the accepted enumeration
bridge. No GPLInduct or GPLGlobal goal theorem has been claimed. These are
unfinished proof obligations, not an environment failure or a disproof.

Earlier ambient IMAGE pieces cannot simply be put into a protected fixed set:
a second source branch at the same point can still be tangent. Previous
parameter pairs must survive by actual C1 estimates, permitting small movement.
The proved stability covers NEW incidences too. No frozen clause was found
false. The gap is construction/integration, not a change of the exact target.

## Self-contained weaker-prover helper (40-70 lines estimated)

A useful missing finite-atlas compactness constant, NOT proved or assumed here:

```lean
theorem compact_finite_chart_control
    {Z : Type*} [MetricSpace Z] {n : Nat}
    (c : Fin n -> OpenPartialHomeomorph Z Poincare4D.GPL.E)
    {K : Set Z} (hK : IsCompact K)
    (hcover : ∀ x ∈ K, ∃ i, x ∈ (c i).source)
    {epsilon : Real} (hepsilon : 0 < epsilon) :
    ∃ delta : Real, 0 < delta ∧
      ∀ x ∈ K, ∀ y ∈ K, dist x y < delta ->
        ∃ i, x ∈ (c i).source ∧ y ∈ (c i).source ∧
          dist (c i y) (c i x) < epsilon
```

Hints: around each point of K choose an ambient open neighbourhood inside one
chart whose coordinates lie in an epsilon/2 ball. Use the compact Lebesgue-
number lemma for this open cover; sufficiently close points lie in one such
neighbourhood. The triangle inequality gives epsilon.
The reference charts and metric are ordinary data; no desired move is an input.
This constant turns summed ambient displacement into final ChartSmall after
several moves. No new dispatch or agent was started.

## Verification

| New module | Official receipt | Exit | Failed official attempts |
|---|---|---|---|
| GPLIncidence | build/GPLIncidence-001.json | 0 | 0 |
| GPLPaste | build/GPLPaste-001.json | 0 | 0 |
| GPLTransport | build/GPLTransport-001.json | 0 | 0 |
| GPLUpdate | build/GPLUpdate-001.json | 0 | 0 |
| GPLCarrier | build/GPLCarrier-001.json | 0 | 0 |
| GPLAudit5 | build/GPLAudit5-001.json | 0 | 0 |

Successful probes preceded these builds: 052/062/064/068/070/071.
Every official attempt passed first time, without warnings or watchdog kills.
New source sizes are 18/267/126/120/59/101 lines; every module is <=300.
No exit-0 source was changed after its official build.

GPLAudit5 traverses every owned declaration in all earlier and new proof
modules, including private/generated names, types, opaque proof values,
constructors and recursor rules. It rejects owned axioms, forbidden safety
modes and implementation overrides and throws on nonstandard closure axioms.
The five exact chart targets remain kernel-checked; the general global target
is explicitly marked OPEN, not asserted. Forbidden CutoffIsotopy module imports
are checked in the full header. Result: 423 owned declarations, 50,988 closure
constants, only propext/Quot.sound/Classical.choice. This is an author audit,
not independent mathematical acceptance by the lead.

VERIFICATION5.json checks all prior exit-0 source/object hashes, both freezes,
new receipts/snapshots/logs/objects, original environment and wrappers. It
records the accepted DeepSeek source hash, failed import and authorized
one-line fallback, plus the compatible generic C0 supplier object hash and
Mathlib gluing provenance. Lexical proof-command scans ignore comments and
strings (the English word admit in a doc comment is not a Lean tactic).
No banned declaration/tactic or new axiom was used.

No network, agents, Git mutation, installation, object copy, dependency rebuild,
environment edit or external write. Previous report/DAG are retained with
continuation5 suffixes. All new exit-0 modules are now read-only. No work is
running. This is a partial checkpoint: native local improvement and global
finite induction are incomplete, as detailed above.
