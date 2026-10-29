# Independent full marked-comparison delta review

**PASS_WITH_SCOPE. No material semantic defect found.** This accepts the exact
new real G-to-marked comparison, its inverse reading and actual-G integer
extension criterion, including their SAME-original consumer. It does not prove
that the integer is zero, identify the marked section with prescribed Whitney
geometry, or prove any standard-handle/DET/Casson/cancellation/Poincare result.

Root proof: `ced548a004a50cd44a2f02aabf22882a3abd9b9d`. Raw freezes:
`6108889289faeef657ba94bb6ec6e9939df591da` and
`edb5fa547a445187a7707a8db5423706ad4a96b6`. Helper proofs:
room `400c459231b7feb42302296e831d1c35341368d2`, inverse continuity
`0744e70be54ec17f32aa1ab74108f1eb9e66259d`, G criterion
`106936fde9f8b997cb66ed5329f3876b47985416`, witness assembly
`0c77f599055997d2544fbd893db22cdb5e6068d1`.
The earlier stage-1 review `32a7785f7a75beaa2b19d0ea0467b68c5dab0c91` remains
accepted. This new proof supplies its previously outstanding comparison and
criterion; the historical stage-1 report is unchanged. No previous library or
stage-1 proof was rebuilt or wholly reaudited. The reviewer wrote no mathematical
or environment source, started no other model, and did not run Lean.

## Actual derivative and a genuine common room

`NativeFreeBoundaryJetCore.lean:14–29` takes E from THIS G's free jets and uses
the supplied equality `G.jets.free.H = G.H` to identify its full native derivative.
The horizontal derivative is the actual cap mfderiv. E is not an independent
successful splitting input; any choice is fixed as an operator by that identity.

`MarkedComparisonRoomCore.lean:25–65` constructs the actual open set
`(G.Omega × ball 0 G.rho) ∩ G.H⁻¹(c.target)`. G's zero law, M.boundary_eq, and
real c.source membership put every `(u,0)` in this room. Compactness of the
literal unit-circle image supplies one **positive** collar radius valid at every
u. The actual composite `c.symm ∘ G.H` is smooth on that room. The product-model
conversion at lines 14–19 changes only the standard complex-product source and
output models; X's target charted space and native tangent topology are fixed.

`MarkedComparisonDerivativeBridge.lean:26–47` proves that M.split's inverse is
the actual native derivative of c.symm at cap(u), using M.split_actual, actual
source membership and the equality-certified base transport. It does not infer
an inverse-chart derivative outside c.target. `MarkedComparisonNormalCore.lean:27–48`
uses the real room to justify both native derivatives and their chain rule,
then the inspected standard-source `product_coordinate_mfderiv` lemma converts
the complex-product self-map to its ordinary real fderiv. Thus

`D(c.symm ∘ G.H)_(u,0) = (M.split u)⁻¹ ∘ E_G(u)`.

There is no assertion that varying target tangent carriers have a constant
product topology, and no inference of continuity from their model-type equality.

## Correct real GL2 direction and literal quotient diagram

`MarkedComparisonNormalCore.lean:51–63` defines C as
`normalChangeEquiv A E_G M.split`, with A the **same** cap mfderiv and both
horizontal laws proved for A. Consequently C takes **G normal coordinates to
marked normal coordinates**, and its value on every w is exactly
`(D(c.symm ∘ G.H)_(u,0)(0,w)).2`. The existing trueNormalQuotientEquiv_change
gives, on every vector of the literal native quotient, `Q_marked = C ∘ Q_G`
(`NormalizedMarkedComparisonMain.lean:32–44`). No abstract replacement quotient,
arbitrary frame, complex linearity or determinant sign premise is introduced.

Forward operator continuity follows from the actual room's continuous fderiv
and the exact operator formula (NormalCore lines 67–75). The inspected Mathlib
`continuous_clm_apply` requires finite-dimensional **domain**; here that domain
is the real two-dimensional complex plane, so this is operator-norm continuity.
`MarkedComparisonInverseContinuity.lean:10–20` applies genuine continuous-linear
operator inversion at each actual equivalence and `inverse_equiv`, supplying
norm continuity of C-inverse rather than assuming it.

`MarkedComparisonQuotientCore.lean:17–28` proves the marked first section has
marked coordinate exactly 1. The quotient diagram therefore gives
`Q_G(sigmaMarked)=C⁻¹(1)`; Main lines 45–61 apply the inverse explicitly. The
reading is this literal continuous, nonzero loop, not C(1) or a homotopic substitute.

## The extension criterion uses THIS G and THIS reading

`GFrameBoundaryObstructionCore.lean:21–54` constructs global coordinates from
the literal `G.jets.free.v` columns, their actual quotient bases and native
smooth-section fields. Auxiliary immersion charts prove smoothness in the
pre-existing native quotient bundle; they do not replace the G frame or topology.
The inspected SmoothNormalCoordinateData and SourceDiskCoordinates definitions
give a real-linear full-disk trivialization in that same quotient topology.

Core lines 62–109 identify its boundary coordinates with Q_G on **every** quotient
vector. The proof compares E_G to the same free derivative using hfree, identifies
its actual vertical basis columns, then uses basis extensionality. Thus even the
auxiliary basis choices cannot change the coordinate reading.
`GFrameBoundaryObstructionMain.lean:17–37` feeds that exact trivialization and
sigma to the existing boundary extension theorem, and proves the resulting loop
equals the supplied actual reading pointwise. It supplies
`HasNonzeroExtension sigma ↔ reading.Nullhomotopic` without a zero/extension input.

`NormalizedMarkedComparisonMain.lean:62–86` applies `integerLoopTarget_holds`
directly to this reading and composes with that IntegerLoopData's null_iff. The
inspected IntegerLoopData requires a genuine real argument, phase law, integral
endpoint change and lift independence. The conclusion is the exact criterion
`HasNonzeroExtension sigmaMarked ↔ integer.value = 0`, not a proof of either side.

## SAME original ledger and actual elimination of hCompare

`OriginalMarkedComparisonAssembly.lean:35–40` destructures and repacks all
18 old normalization witnesses/proof fields **using the same local values**:
epsilon/N/Z/G', both H equalities, domains/radii/rooms, branch signs/transition,
all-normal frontier law and all old caller cuts. Only the comparison callback
is appended. hfree for THAT G' is derived as `hFH.trans hH.symm`, using both old
endpoint identities; no normalization or cut is selected again.

The actual original Ready adapter (lines 56–81) keeps its first 18 cap fields
unchanged, supplies c.source membership from the actual incoming marked annulus,
and transports the entire remaining existential/conjunction prefix with
Exists.imp/And.imp_right. It upgrades only the retained normalization predicate
and preserves the old marked-frame existence proof. A mechanical target comparison
confirms the same whole old prefix, selected SDR U, Pcap/Gcap, cuts and marked
suffix. Forget (lines 43–52,95–113) drops only the callback and preserves the
same normalization and original F/g witness.

The callback quantifies over every actual MarkedBoundaryFrame for the same cap,
chart and beta. In the original result it is nonvacuous: the retained stage-1
ledger contains Nonempty of that very frame. `OriginalMarkedComparisonMain.lean:10–23`
actually supplies `normalizedMarkedComparisonTarget_holds` to both conditional
assembly helpers. Hence the final original-only T/hT/w target has no successful
comparison, orientation, zero, extension or Whitney-identification input.

## Source-bound verification and boundaries

All eleven new root source files match fixed ced548a00, and all ten borrowed
source files match their four fixed helper proofs. The three new raw source
files match their pre-producer freezes. Bounded independent read-only checking
passed all **21** new successful receipts: current/pre/post/snapshot source,
logs, objects, archived/current environments, wrappers, zero warnings/errors,
and actual first effective providers. Unique borrowed module copies match their
compiled objects; inherited providers and explicit aliases remain fixed. No
retired wholesale native-atlas alias or safety bypass was found.

The root AuditOriginalMarkedComparison source was inspected: it checks all 32
owned modules including private/generated declarations, standard3 only,
no axiom/unsafe/partial/implementedBy, strict actual value-and-type closure,
27 required supplier uses and five literal raw producer types. Its recorded
ALL189/private0/generated47/closure99429/std3/no-unsafe is **root kernel evidence**,
not a reviewer rerun. The old stage-1 source bytes remain unchanged; its already
accepted baseline and old warning policy were not reprocessed as new results.

Acceptance covers the exact full comparison/criterion contract only. The marked
section's prescribed geometric Whitney/attaching meaning, its actual integer
value or vanishing, a fully marked standard kinky-block map, DET, arbitrary
Casson/shrinking, marked cancellation, SAME-W product and full Poincare remain
unproved by these modules. No old protected-beta zero theorem is transferred to
this different actual cap.
