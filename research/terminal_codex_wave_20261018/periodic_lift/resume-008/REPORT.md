# Independent review: frozen Clasp homology resume-005

**Bounded PASS. No mathematical source defect was found.** All four complete
frozen sources were freshly compiled with official Lean 4.35.0, with zero target
diagnostics. Native ownership, axiom and safety inspection passed for all
**95 compiled declarations**, including the six declarations of `Audit005` and
all 31 private/generated names. Only `propext`, `Classical.choice` and `Quot.sound`
occur. This is an independent worker review; root retains acceptance and integration.
The original 4D Poincare formalization remains incomplete.

Reviewer: gpt-6.1-sol, max. The reviewer authored none of the four targets.
Only new files in this `resume-008` directory were written. No agents, research
skills, external messages, publication, canonical edits or dependency changes were used.

## Mathematics actually proved

The three mathematical sources produce the claimed actual homology maps and
identities. Their closed clasp consumers take only the Boolean sign and an
actual integral circle homology class. They do not assume zero-framing,
recognition, a bounding chain, an intersection-to-linking formula, or their
intended output.

* `ClaspHomologyProduct.lean:50`: for path connected topological X,Y and concrete
  basepoints x,y, actual Hurewicz surjectivity/naturality and the actual product
  of fundamental groups give
  `leftAxis_* fst_* a + rightAxis_* snd_* a = a` in integral H1(X×Y).
  The proof correctly converts the native End/asHom representation. It then
  proves the H1 effects of circle multiplication, squaring, inversion and signed
  double powers. The general source of `pair_homology` need not be path connected;
  no path connectedness of either knot complement is used. The product port is
  explicitly attributed to the native source. The unbuilt FirstHomologyProduct
  object is not imported or silently supplied.
* `ClaspComplementHomology.lean:80`: the actual map
  `T_b(q,u)=orientedTube b(q,u/200)` lands in the ORIGINAL CORE COMPLEMENT.
  Full-tube injectivity and the proved nonzero normal norm 1/200 discharge
  avoidance. With `L_b(q)=T_b(q,1)` and `M_b(u)=T_b(1,u)`, literal factorization
  of the frozen parallel proves
  `P_b* c = L_b* c + c_b • M_b* c`, where `c_false=-2`, `c_true=+2`.
  The formula refers to actual induced singular homology maps, not numerical
  diagnostics declared to be linking numbers.
* `ClaspPunctureExcision.lean:218`: in the ORIGINAL PARALLEL COMPLEMENT it proves
  `core_b* c = sum_k localContribution b k (localDiskClass c k)`.
  These are actual relative homology classes, actual local pair inclusions,
  the actual frozen disk map on relative homology, and the actual connecting
  map. The final theorem eliminates the excision/assembly premise.

The first complement removes `sphereCurve b`; the second removes
`sphereParallel b`. They have not been identified or interchanged.
`zeroFraming_iff_longitude_relation` is a sound equivalence recording the
remaining longitude equation, and is not presented as a proof of either side.

## Geometry, premises and signs checked

The original sphere is literally the complex-pair subtype
`norm(z)^2+norm(w)^2=1`. The normal disk is the frozen radius-1/100 disk, and the
torus and parallel use its literal radius-1/200 points. `fixedLongitude` uses
exactly `halfNormal=1/200`. `orientedParameters` conjugates the normal disk for
**both** Boolean signs. That reflection remains inside the torus, longitude,
meridian and parallel maps. `frozen_parallel_factorization` is pointwise `rfl`
with the frozen `(q,q^c_b/200)` parameter, so there is no radius, phase,
reflection or sign substitution.

The disk input is the actual frozen continuous spanning disk MAP, already
proved noninjective in accepted resume-004; embedding is neither assumed nor
needed for this relative homology argument. The exhaustive accepted intersection
equivalence proves its entire preimage of the parallel is the four literal
points `-197/600`, `197/600`, `i*199/200`, `-i*199/200`, with respective parallel
parameters `1,-1,i,-i`. All four lie strictly inside the original closed unit disk.

The target proves pairwise puncture distance at least 1/2, openness and pairwise
disjointness of radius-1/1000 balls in the native disk subspace, openness of the
finite-point complement A, and `(union U_k) union A = D`. These are precisely
all hypotheses of the native disjoint relative excision theorem in degree 2.
Contractibility comes from the actual convex closed unit disk and its zero
witness. The actual connecting equivalence then defines the disk relative class
from the literal boundary class. Excision inversion and the actual finite
ModuleCat coproduct/direct-sum reconstruction give its four local components.
The exact preimage law builds `(D,A) -> (SphereThree,B_b)`; connecting naturality
and the original boundary identity give the displayed core formula. There is
no hidden local orientation, normal chart or transversality premise.

The marked dotted circle `{(0,w):|w|=1}` and reference core `{(z,0):|z|=1}` are
distinct; the first-coordinate deletion in StandardDottedComplement agrees
with the former convention. The full tube has `Re(w)>=1/3`; `>=3/8` is the core
bound only. The author has already stated this distinction correctly here.
Detailed source/API inspection notes are in [REVIEW_NOTES.md](REVIEW_NOTES.md).

## Fresh native gate and provenance

The gate adapts the accepted
`research/parallel_codex/casson_clasp_intersection_independent/verify.py`
(SHA256 `9c5b31cf19aba3b6f64161443754c8e9d4a6173717fa289bc8293b9d79324861`).
The adaptation and exact commands are retained. Final objects are in the
initially absent `objects-fresh2` prefix; earlier local objects and all author
005 target prefixes are excluded from the final loader.

Only the two specified ROOT_ACCEPTED research prefixes follow the fresh prefix:

1. `research/parallel_codex/casson_clasp_intersection_independent/objects`,
   verification SHA256 `7b8caf8913c86b84dabf40e3ef80075762763d3111c079813d30969c25498799`.
2. `research/terminal_codex_wave_20261018/periodic_lift/resume-005/objects`,
   verification SHA256 `1b14dfd9d5d6a7a149c17eed6c18b22c2ed0b94a1fb5048fecbf301246907f92`.

Both exact root receipts were verified. Five old003 and three old004 research
modules are actually loaded. The other two old004 mathematical objects are
available accepted prerequisites but are not in this closure. All 6,940 native
modules were already in accepted closures; **zero additional native dependencies**
were introduced. These prerequisites are reused read-only, not freshly rebuilt
or claimed to have received a new declaration-level audit in this review.
Author003/004 object hashes match the selected peer objects for provenance,
but their directories are not loader prefixes.

| Complete source | All declarations | Private/generated |
| --- | ---: | ---: |
| ClaspHomologyProduct | 27 | 9 |
| ClaspComplementHomology | 21 | 8 |
| ClaspPunctureExcision | 41 | 9 |
| Audit005 | 6 | 5 |
| Total | 95 | 31 |

The 89 mathematical declarations and all six author-auditor declarations were
enumerated by actual owning module, without a namespace filter, after disabling
export filtering. Native `collectAxioms` inspected every declaration. Owned
axioms, unsafe/partial declarations and implemented-by overrides are rejected.
The independent helper itself has zero compiled declarations, checked natively.
The author auditor was also run against the fresh prefix and matches the
independent census exactly; the frozen author census matches as well. All four
fresh target objects exactly reproduce the author final certified hashes.

The recursive real-source import closure is exactly the actual native loader:
**6,952 modules**, including the four fresh targets and eight accepted research
prerequisites. Each selected object, resolved physical object, complete source,
present olean/IR/ilean companion and configuration file is hashed. Source headers
are checked against actual native selection, and own target selections point to
the new objects. **66,216 original fixed input hashes and 15 completion input
hashes are unchanged.** All 61 fixed author artifacts and 223 earlier worker
files in the preservation snapshots remain unchanged.

Two reviewer-tool issues are retained, not hidden as target-source failures.
Attempt 001 compiled all targets and passed the independent census but its
optional author-auditor runtime lacked official `lean` on PATH. Fresh2 repeats
all four whole builds with the official bin first on runtime PATH and passes
both native censuses. A supplementary helper counter was then inferred as
MessageData; explicit Nat fixes it and the complete helper check passes with
`HELPER_TOTAL 0`. `finish_gate.py` completes the original before/after gate
without modifying its source or mathematical targets. Both attempts' emitted
objects are byte-identical, including the declaration-free helper. Exact failed
and successful logs, commands and reasons are retained in verification.json.

The author artifact manifest's event-stream hash predates later messages.
Only that mutable `events.jsonl` differs, as anticipated by the assignment;
it is recorded separately and excluded from acceptance. Every fixed artifact
and all four authoritative source hashes match. `STEERING.md` was reread before
handoff: it still describes resume-007. The newer explicit assignment and
resume-008/RESUME.md govern this review; no earlier frozen file was changed.

## Scope of PASS and pending work

PASS covers exactly the actual product/signed-power homology bridge, the literal
corrected-parallel identity, and the actual four-puncture excision consumer.
No local class is yet identified with a signed common oriented meridian, and
none of the four local terms is evaluated or proved to sum to zero. Numerical
determinant cancellation is not a proof of those homology statements. A future
vanishing in the parallel complement would still require a proved symmetry/
duality and detection argument, or a direct producer for the parallel class in
the core complement, to prove ZeroFraming. Root's separately authored reverse-disk
consumer may use these actual mechanisms; it must supply its own geometric
construction and transports.

There is no proof here of zero-framing, linking symmetry, a geometric linking
invariant, Whitehead recognition, Casson standardness or the original Poincare
theorem. Those are not asserted by these sources and were not demanded as
extra acceptance conditions. This review found no blocking issue in the stated
proved content.

Primary evidence: [verification.json](verification.json),
[compiled-declarations.json](compiled-declarations.json),
[compiled-declaration-safety-flags.json](compiled-declaration-safety-flags.json),
[actual-loader.json](actual-loader.json), [SOURCE_FREEZE.json](SOURCE_FREEZE.json),
[hashes-before.json](hashes-before.json), [hashes-after.json](hashes-after.json),
[completion.log](completion.log), and [FINAL_REVIEW_FREEZE.json](FINAL_REVIEW_FREEZE.json).
