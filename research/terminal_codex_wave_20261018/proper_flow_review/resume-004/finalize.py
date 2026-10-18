"""Write/freeze this bounded NONAUTHOR review; never write an imported file."""
from pathlib import Path
from datetime import datetime, timezone
import hashlib
import json

R = Path(__file__).resolve().parent
ROOT = R.parents[3]
A = R.parents[1] / 'casson_whitehead_geometry/resume-008'
E = R / 'evidence'


def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def read(p):
    return json.loads(p.read_text())


def save(p, value):
    p.write_text(json.dumps(value, indent=2, ensure_ascii=False) + '\n')


def link(label, path, line=1):
    return f'[{label}]({path}:{line})'


def main():
    v = read(E / 'native-verification.json')
    m = read(R / 'MATHEMATICAL_REVIEW.json')
    assert v['status'] == 'NATIVE_PASS_PENDING_INDEPENDENT_MATHEMATICAL_REPORT'
    assert m['status'] == 'PASS_BOUNDED_MATHEMATICAL_REVIEW'
    assert all(c['result'] == 'PASS' for c in m['claims'])
    sources = read(E / 'source-resolution.json')
    entries = [(n, [(1, 9999)], 'All own source body') for n in v['fresh_whole_sources']]
    references = [
        ('SignedClaspCurve', [(1, 181)]),
        ('SignedClaspTube', [(1, 290)]),
        ('SignedClaspConsumer', [(1, 139)]),
        ('ReverseClaspNormalCoordinates', [(65, 93)]),
        ('GlobalSelfPlumbing', [(15, 125), (232, 289)]),
        ('FiniteSingleCancellation', [(1, 185)]),
        ('FiniteCorrectedOuterMark', [(1, 169)]),
        ('StandardDottedComplement', [(1, 163)]),
        ('StandardSliceCut', [(1, 177)]),
        ('ParentCocore', [(1, 105)]),
        ('CutParent', [(1, 198)]),
        ('CutParentCross', [(1, 82)]),
        ('CutParentBall', [(1, 103)]),
        ('HalfOutsideCollar', [(10, 158)]),
        ('HalfRoofBoundary', [(1, 87)]),
        ('KinkyPlumbing', [(1, 92)]),
        ('CrossGauge', [(1, 102)]),
        ('ClosedCrossBall', [(1, 150)]),
        ('ClosedCrossBoundary', [(1, 150)]),
        ('StandardKirbyReference', [(16, 48), (97, 125)]),
        ('DumbbellAmbientStraightening', [(1, 120)]),
        ('ActualStandardFold', [(1, 9999)]),
        ('CocoreStandardAttachment', [(1, 9999)]),
        ('StandardFoldComparison', [(1, 100)]),
        ('StandardSliceCutBall', [(165, 235)]),
        ('CoreExplicitCancellation', [(1, 9999)]),
        ('SingleKinkCancellation', [(1, 170)]),
    ]
    entries += [(n, rs, 'Critical consumed frozen definitions/statements/implementations; '
                 'prior declarations not recertified') for n, rs in references]
    ledger = []
    for suffix, ranges, scope in entries:
        matches = [n for n in sources if n.split('.')[-1] == suffix]
        assert len(matches) == 1, (suffix, matches)
        n = matches[0]
        p = Path(sources[n]['source'])
        lines = len(p.read_text().splitlines())
        assert sha(p) == sources[n]['sha256']
        ledger.append(dict(module=n, source=str(p), sha256=sha(p), source_lines=lines,
                           read_ranges=[[lo, min(hi, lines)] for lo, hi in ranges],
                           review_scope=scope))
    save(E / 'manual-source-review.json', ledger)
    frozen = read(E / 'fresh-object-artifacts.json')
    objects = {}
    for n, family in frozen.items():
        actual = {}
        for p, h in family.items():
            path = Path(p)
            assert path.is_relative_to(R / 'objects') and not path.is_symlink()
            assert sha(path) == h
            actual[p] = dict(sha256=h, bytes=path.stat().st_size)
        objects[n] = dict(source=sources[n]['source'], source_sha256=sources[n]['sha256'],
                          object_artifacts=actual, newly_compiled=True,
                          output_initially_absent=True,
                          equals_author_final=v['fresh_objects_equal_author_final'][n])
    save(R / 'OBJECT_MANIFEST.json', dict(fresh=objects,
        reused_readonly_manifest='evidence/cache-provenance.json',
        reused_objects=6973, accepted_research_objects=22, original_native_objects=6951,
        additional_native_outside_accepted_manifest=0, no_author008_target_fallback=True))
    owned = read(E / 'all-owned-declarations.json')
    save(E / 'all-owned-safety.json', dict(
        basis='Native guards preceding each emitted DECL row in independent-all-owned.log; '
              'all 107 rows emitted with exit code zero. These booleans record the passed '
              'guards, not lexical guesses.',
        declarations=[dict(module=d['module'], name=d['name'], own_axiom=False,
                           unsafe=False, partial=False, implemented_by=False,
                           axioms=d['axioms']) for d in owned]))
    f = ROOT / 'stable435/formal/Poincare4D'
    old = A.parent
    cut = lambda label, line: link(label, A / 'ClaspRelativeCutBands.lean', line)
    end = lambda label, line: link(label, A / 'ClaspRelativeEndDisks.lean', line)
    co = lambda label, line: link(label, A / 'ClaspOriginalBandCoordinates.lean', line)
    report = f'''**PASS — bounded NONAUTHOR review of frozen Casson008 cut-band geometry.**

Reviewer: gpt-6.1-sol/max. The four frozen whole sources were read and independently
compiled with official Lean 4.35.0. The band, disk, foot, sphere-coordinate and
chosen-map restriction claims have their stated bounded scopes. No mathematical
source defect was found. This review does not establish ambient relative recognition,
Casson standardness, or the original topological 4D Poincare theorem. Root acceptance
and canonical integration remain separate.

The reviewed packet is `{A}`. I read its complete HANDOFF, SPEC,
SIGNATURE_AND_PRODUCERS, verification, source hashes, artifact freeze and freeze-scope
note, as well as the applicable steering. No source from author009 is imported or
reviewed. Proper-flow contract003 is preserved as frozen evidence and is not a
mathematical prerequisite of this packet.

| Whole source | Lines | All owned declarations | Generated/internal | Private |
| --- | ---: | ---: | ---: | ---: |
| ClaspRelativeCutBands | 258 | 40 | 12 | 0 |
| ClaspRelativeEndDisks | 207 | 39 | 17 | 0 |
| ClaspOriginalBandCoordinates | 185 | 22 | 7 | 0 |
| Audit008 | 30 | 6 | 5 | 0 |
| Total | 680 | 107 | 41 | 0 |

There are 650 mathematical source lines and 101 owned mathematical declarations;
the remaining 30 lines and six declarations belong to the actual command auditor.
The census includes generated definitions and proofs. “Private/generated 41” in the
author's prose resolves here to 41 native internal-detail names and zero private names.

1. **The literal corrected source and independently frozen target agree on the
   parameter being decomposed.** {cut('originalMark and rawOriginal_corrected',17)}
   retains `markingTwist (oneSign b)` in the original source. The accepted
   {link('correctedParameter and correctedCandidate',old/'resume-003/SignedClaspConsumer.lean',41)}
   use that same twist followed by `parameterCoordinates`. Its inverse cancels the
   coordinate homeomorphism, not the twist. Thus with `p=correctedParameter b a`,
   the literal original source is `rawOriginal b p` and the literal target is
   `orientedTube b p`. The original whole-disk coordinates are `3q` and `(25/2)v`
   ({cut('coordinate proofs',35)}). The scale is exactly the inverse of the frozen
   `(2/25)` normal scale. The accepted whole-disk and rim formulas in
   SignedClaspConsumer:59–79 confirm that centers and rims have not been discarded.
   {cut('both_marks_cut_decomposition',215)} covers every original `a`, choosing
   the right half when `Re(q)≥0` and the left otherwise. At `Re(q)=0` either
   closed-half domain is legitimate. This is a pointwise simultaneous decomposition,
   with the same `p` on both sides and the same original sign `b` throughout.

2. **The bands live in the actual cut spaces and are closed embeddings.**
   {cut('originalBand',77)} is a lift of the actual original `outerMarkOutside`
   through the original `cutLower`; its side condition follows from the literal
   base `3q`. Folding recovers `rawOriginal` exactly. On the target, the original
   polar coordinates of `orientedTube` determine the radial-body component.
   {cut('target_phase',122)} cancels the positive height, retaining the frozen normal
   reflection: ReverseClaspNormalCoordinates:75 proves that reflection preserves
   `base`. The two closed times are `(3/4)X` and `1+(3/4)X`, with
   `X=(1+Re(v))Re(q)`, positive radial factor and `|X|≤101/100`. They lie in `[0,1]`.
   The exponential identity uses integer shifts 0 and 1, so
   {cut('targetBand_fold',181)} recovers the frozen target, including both endpoints.
   {cut('both embedding proofs',199)} combine continuity, injectivity through the
   full folded original/target maps, compact closed band domains, and the existing
   Hausdorff cut spaces. This supplies actual closed embeddings rather than merely
   embedded central arcs. The folded target lies on the physical spherical face
   by targetBand_sphereFace:232; no open four-dimensional interior substitute is used.

3. **The generator avoidance is for the entire literal finite-radius cylinder.**
   {cut('targetBand_disjoint_generator',240)} names exactly
   `FiniteSingleCancellation.tubeRadius (oneSign b)` and the complete
   `StandardSliceCut.tubeLift` on `I × closedBall 0 r`. An intersection would fold,
   using the actual `fold_tubeLift`, to an intersection of the frozen candidate
   with `actualReferenceGenerator b`. The accepted
   {link('whole-generator disjointness proof',old/'resume-003/SignedClaspConsumer.lean',121)}
   and SignedClaspTube:271–285 compare whole normal disks: the target normal real
   part is at least `1/3`, whereas the generator radius is less than `1/8`.
   The finite radius itself is the original ExplicitFiniteGeneratorTubes radius
   (FiniteSingleCancellation:99–108), not the independent candidate radius `1/100`.
   The inverse corrected parameter in the proof supplies actual target range
   membership; no surjectivity of an unrelated replacement mark is presumed.

4. **Both full end disks and both closed endpoints are computed.**
   {end('bandEnd and endNormal_value',21)} allow every `v : closedBall (0:ℂ) (1/100)`.
   At `q=+i` and `q=-i` the crossing term vanishes, and the retained reflection
   gives precisely `5/8+conj(v)/8` and `3/8-v/8`. These formulas hold for both signs.
   {end('endBody_value and endBody_spherical',61)} put the complete disks at
   `(height(normal),normal)` on the actual radial body's spherical face.
   {end('sourceEndCocore and originalBand_endpoint',82)} give the actual original
   co-core coordinates `(+3,(25/2)v)` and `(-3,(25/2)v)`. The source radius is
   exactly `1/8` after scaling, including its rim. Target endpoints have times
   exactly 0 or 1 according to the side; neither time endpoint is removed.

5. **Foot intersections and mutual disjointness have the stated cut-open scope.**
   {end('target own-foot equivalence',121)} reduces own-foot membership to
   `X=0`, then to `Re(q)=0` by the strictly positive radial factor. On the unit
   circle this is exactly `q=±i`. Reaching the opposite target foot would require
   `|X|=4/3`, contradicting `101/100`. The source
   {end('own-foot equivalence',152)} uses the actual original cut-set criterion
   `Re(base)=0`, then `base=3q`. Together with the whole endpoint equations these
   characterize exactly the two disk intersections with the complete assigned
   foot. The other foot is excluded by injectivity of actual `cutLower` and its
   Sigma side tag. The same tag proves originalBands_disjoint:185. For
   targetBands_disjoint:194, equality would imply equality of the whole frozen
   tube parameters after folding, while the two cut times differ by 1. These
   statements hold before folding. The matching endpoint disks on opposite feet
   are identified by the original fold, as StandardSliceCut:100–123 explicitly says.

6. **The original S3 coordinates are derived from the real inverse collar.**
   {co('sourceArm_time',36)} uses the generic radial-interior equivalence from
   {link('HalfRoofBoundary',f/'HalfRoofBoundary.lean',28)}. If the collar time were
   below 1, the actual outer base would have norm less than 3, contradicting
   `‖3q‖=3`. This proof has no `Re(q)≠0` premise. In particular it avoids the
   specialized halfCollar_time_one_iff_outer:60, whose nonzero-real-part premise
   would exclude the endpoints. The genuine inverse-collar base and normal
   formulas (HalfOutsideCollar:145–156) yield
   `z=(3q-center(side))/|3q-center(side)|` and `w=(25/2)v`.
   {co('originalBand_cross_coordinates',79)} then evaluates the existing
   CutParentCross collar coordinates at time 1. Side false is `(z,w)`; side true
   is the ORIGINAL `KinkyPlumbing.signedSwap b (z,w)`. KinkyPlumbing:38–58 exchanges
   the coordinates and conjugates both exactly when `b=true`. This convention
   is preserved, not replaced by an inferred crossing sign.

   {co('sourceCrossBand_gauge',91)} uses `‖z‖=1`, `‖w‖≤1/8` and signedSwap gauge
   invariance to prove the actual closed-cross gauge is 1. ClosedCrossBoundary:45
   and ClosedCrossBall:13 then give
   {co('originalBallBand_coordinates and originalBallBand_sphere',111)} as the
   inverse Euclidean norm times `ClosedCrossBall.coordinates(sourceCrossBand ...)`.
   StandardKirbyReference:19–46 fixes `E4=EuclideanSpace ℝ (Fin 4)` and proves
   its norm square is `‖z‖²+‖w‖²`. Thus the result is in the actual original
   Euclidean S3, including normal rims and the closed band ends. The collar proof
   also prevents a zero-direction normalization from being smuggled into this formula.

7. **Whole-foot restriction and the final endpoint consumer use the same chosen map.**
   {co('actualCutComparison',130)} is exactly `actualBallExtension b` followed by
   the inverse `cutBallHomeomorph b ...`; the same maps occur in
   {link('parentHomeomorph_ballFold',f/'Freedman/Casson/FiniteCancellation/CoreExplicitCancellation.lean',98)}
   and SingleKinkCancellation:124. The selected ambient map is chosen after an
   actual existence theorem (DumbbellAmbientStraightening:30–47). Its full-ball
   specification proves its feet and tube restrictions; it does not prescribe
   the retained outer-band restriction.

   {co('actualCutComparison_feet',143)} quantifies over EVERY original co-core
   point and both feet. ActualStandardFold:18 and CoreExplicitCancellation:29
   give the two whole-foot equations. Cancelling the same footCoordinates
   homeomorphism gives the common foot map
   `originalFootCoordinates b = normalized b ≫ footCoordinates b ... .symm`.
   {co('original_endpoint_parentComparison',171)} substitutes the whole source
   endpoint equation into the actual parent comparison, then uses that same
   full-foot restriction. Its result is exactly
   `fold(feet side(originalFootCoordinates b(sourceEndCocore upper v)))`.
   Although written in the common raw coordinates, these are the original
   corrected endpoints at `a=(correctedParameter b).symm(pole upper,v)` by item 1.
   There is no new chosen ambient map or premise carrying the desired output.

   In particular, the theorem does not identify this foot image with `endBody upper v`.
   SPEC:51–52's “endpoint identification” must be read with its explicit limitation
   at SPEC:65–68 and HANDOFF:63–66: this packet evaluates the endpoint images;
   constructing a common foot homeomorphism that matches the independent target
   disks, and placing both whole bands relative to the feet and generator,
   remain open. No source/target matching formula beyond the proved restrictions
   is assumed or inferred.

The hashed manual-read ledger is `evidence/manual-source-review.json`; the
claim-by-claim assessment is `MATHEMATICAL_REVIEW.json`. The ledger distinguishes
reading all four target bodies from reading the critical old definitions and
implementations. Imported old declarations are reused, not given a new blanket
mathematical certification by this review.

The fresh gate used
`toolchains/lean-4.35.0-darwin_aarch64/bin/lean`, version 4.35.0, commit
`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`; executable SHA-256
`d1d9c26a539f54fe839d2aa7760bf1ac1dd76a30b26e2c9684bebf2900038fcf`.
Each complete frozen source was passed directly to native Lean with
`--root=<author008>`, `-DautoImplicit=false`, and output under this review's
initially empty `objects` directory. All four objects were initially absent,
all compile logs are empty, and all four resulting objects equal the frozen
author-final object bytes. No old source, reference library, canonical object or
earlier reviewer object was rebuilt.

The selected research prerequisites are the exact ROOT_ACCEPTED peer objects:

| Accepted source batch | Selected peer prefix | Objects in this closure |
| --- | --- | ---: |
| 007 | periodic_lift/resume-010/objects | 3 |
| 006 | periodic_lift/resume-009/objects | 6 |
| 005 | periodic_lift/resume-008/objects-fresh2 | 3 |
| 004 | parallel_codex/casson_clasp_intersection_independent/objects | 5 |
| 003 | periodic_lift/resume-005/objects | 5 |

The 007 receipt independently accepting the literal original ZeroFraming is
`periodic_lift/resume-010/root-acceptance.json`, verification SHA-256
`822a9db780c224d3ecf556ed6f8003a6f1724c74e7ef660272c11b69d7a2f92b`.
The 003 acceptance receipt is on author003 and points to the periodic_lift005
independent review. All five acceptance chains, complete reviewer freezes and
exact selected source/object hashes were checked before use, then protected
through the run. `prerequisite-selections.json` records every substitution of
an author historical object by the hash-equal accepted physical peer object.

There are 6,973 reused objects: these 22 research objects and 6,951 original native
modules, all with the exact source/physical-cache pairs already in the accepted
007 closure. The additional-native manifest is empty; no extra native source
outside that accepted manifest is being treated as previously certified.
There is no author008 target fallback and no author009 prefix. Real recursive
source-header traversal yields 6,977 modules including the auditor, exactly the
native environment header and `findOLean` set. Every reused selected path,
resolved physical object, whole-object hash and available cache-family companion
hash is recorded. Companion presence is not asserted to mean a companion was loaded.
The author's source-import-headers file describes only its four direct sources;
this independent recursive census is separately recorded in source-resolution.json.

An independent stdin native owner audit, after importing the fresh auditor object,
uses `env.setExporting false`, module ownership and recursive `collectAxioms` on
all 107 owned declarations. It rejects an own axiom, unsafe/partial declaration,
or implemented_by attribute before emitting each census row. Every row passed;
the only observed transitive axioms are `propext`, `Classical.choice`, `Quot.sound`.
The author auditor itself contributes `main` plus five generated declarations,
all checked by this independent audit. The exact 107-name census, flags and axiom
sets agree with the author's frozen census. `ALL_OWNED_DECLARATIONS.tsv`, the
JSON census, safety ledger and full native log preserve this evidence. No old
declaration census was repeated.

The mechanical comment/header parser and cache-family enumeration are adapted
from the existing accepted proper-flow gate, with the previous contract003 gate
as a read-only pattern. This shared infrastructure is distinct from the
independent mathematical source review above. Narrow changes select these four
modules, the five exact accepted prefixes and these ownership guards. Two setup
attempts are preserved under `attempts/`: one exposed stale historical event
hashes in old author005/006 manifests; the other corrected the review script's
assumption that the author's four-entry direct-header manifest was recursive.
Both stopped before any Lean compilation. No author proof was changed.

The old author005 and006 `events.jsonl` already differ from their historical
artifact entries. Their expected and observed hashes are explicitly recorded in
historical-event-streams.json and those two orchestrator event streams are
excluded from the old artifact lock. This is not an exclusion for mathematical
sources, objects, logs, verification, receipts or other frozen evidence. All
current author008 artifacts match its actual freeze. All 66,574 captured source,
cache-family, tool, config, accepted-receipt and protected-artifact hashes agree
before and after the gate. The finalization check repeats this comparison.

`SOURCE_FREEZE.json` and source-sha256.json commit the four exact frozen sources;
`OBJECT_MANIFEST.json` and the cache provenance commit fresh and reused objects.
`verification.json` is the bounded review verdict. FINAL_REVIEW_FREEZE.json and
artifact-sha256.json freeze this review's final evidence; they exclude only their
own self-referential manifests and externally controlled runtime/acceptance files
listed in FREEZE_SCOPE.md. All review writes belong to resume-004. Old proofs,
author freezes, canonical/reference sources, toolchain and configs remain read-only.

The remaining construction is simultaneous ambient relative recognition with
compatible complete-foot and extendable generator seam maps. These calculations
and prior ZeroFraming do not construct it. There is no new recognition adjunction
homeomorphism, Casson standardness proof or Poincare completion in this review.
'''
    (R / 'REPORT.md').write_text(report)
    (R / 'FREEZE_SCOPE.md').write_text('''This NONAUTHOR review freezes all review-authored files, evidence,
four fresh object files and preserved mechanical setup-attempt history.
The self-referential manifests FINAL_REVIEW_FREEZE.json and artifact-sha256.json
are excluded from their own file map. Externally controlled RESUME.md,
STEERING.md, process.json, previous-process.json, events.jsonl, stderr.log,
exit.json, FINAL.txt and root-acceptance.json are excluded. They are not
reviewer mathematical outputs and may be supplied by the root/orchestrator.
Any finalize.log is excluded runtime progress; the final results and full
native logs are separately frozen under evidence/.
No acceptance receipt is written by this reviewer. Imported sources, objects,
earlier reviews and canonical/reference/tool/config files remain read-only.
Exact imported file hashes are recorded before, after and at finalization.
''')
    (R / 'SETUP_HISTORY.md').write_text('''Two pre-compilation mechanical setup stops are preserved.

setup-001: the old author005 artifact manifest contains a stale events.jsonl
hash. Examination also identified the old author006 event-stream mismatch.
The final gate excludes only those two historical orchestrator event streams
and records both expected/observed hashes; every other locked entry is strict.

setup-002: the reviewer gate compared the full recursive closure to the author's
four-source direct-header manifest. The corrected gate compares all recursive
headers against the full frozen native cache set and checks the four direct
source-header entries separately. This is a reviewer infrastructure correction.

Neither attempt invoked Lean or produced a mathematical object. Final native
builds, loader runs and owned audit all passed. Author proofs/evidence were not
patched. An unsuccessful read-only ps query was denied by the sandbox; no
permissions, security settings or configuration was changed.
A Python py_compile syntax check also attempted its default external bytecode
cache and was denied. Subsequent syntax checking used ast.parse with python3 -B,
and finalization runs with -B. No external cache write succeeded.
''')
    print('REPORT AND MANIFESTS WRITTEN; FINAL READONLY HASH CHECK STARTING', flush=True)
    before = read(E / 'hashes-before.json')
    assert before == read(E / 'hashes-after.json')
    final = {}
    for i, (p, h) in enumerate(sorted(before.items()), 1):
        observed = sha(Path(p))
        assert observed == h, ('readonly change at finalization', p)
        final[p] = observed
        if i % 12000 == 0:
            print('FINAL HASHES', i, '/', len(before), flush=True)
    save(E / 'hashes-final.json', final)
    save(E / 'final-readonly-check.json', dict(status='PASS', hashes=len(final),
        equals_before_and_after=True, author008_frozen_artifacts_unchanged=True,
        accepted_peers_and_contract003_unchanged=True,
        historical_event_stream_exclusions='historical-event-streams.json',
        recorded_utc=datetime.now(timezone.utc).isoformat()))
    out = dict(v)
    out.update(status='PASS_BOUNDED_NONAUTHOR_CASSON008_CUT_BAND_GEOMETRY',
        native_gate_status=v['status'], mathematical_review_status=m['status'],
        all_four_whole_sources_read=True, exact_critical_frozen_implementations_read=True,
        mathematical_claim_checks={c['id']: c['result'] for c in m['claims']},
        source_defects=[], source_changes=[],
        original_native_objects_reused=6951, original_native_rebuilds=0,
        final_hash_count=len(final), before_after_final_hashes_unchanged=True,
        native_verification_sha256=sha(E / 'native-verification.json'),
        report_sha256=sha(R / 'REPORT.md'), mathematical_review_sha256=sha(R / 'MATHEMATICAL_REVIEW.json'),
        object_manifest_sha256=sha(R / 'OBJECT_MANIFEST.json'),
        manual_source_review_sha256=sha(E / 'manual-source-review.json'),
        root_acceptance_status='PENDING_ROOT_REVIEW_SEPARATE_FROM_THIS_VERDICT',
        bounded_limitations=m['remaining_gaps'],
        historical_event_manifest_drift_disclosed=True,
        own_all_axiom_flags_false=True, own_all_unsafe_flags_false=True,
        own_all_partial_flags_false=True, own_all_implemented_by_flags_false=True,
        finalization_utc=datetime.now(timezone.utc).isoformat())
    save(R / 'verification.json', out)
    exclusions = {'FINAL_REVIEW_FREEZE.json', 'artifact-sha256.json', 'RESUME.md',
        'STEERING.md', 'process.json', 'previous-process.json', 'events.jsonl',
        'stderr.log', 'exit.json', 'FINAL.txt', 'root-acceptance.json', 'finalize.log'}
    artifacts = {}
    for path in sorted(R.rglob('*')):
        if path.is_file() and path.relative_to(R).as_posix() not in exclusions:
            assert not path.is_symlink()
            artifacts[path.relative_to(R).as_posix()] = dict(sha256=sha(path), bytes=path.stat().st_size)
    freeze = dict(status='FROZEN_BOUNDED_NONAUTHOR_REVIEW',
        verdict=out['status'], root_acceptance_performed=False,
        artifacts=artifacts, artifact_count=len(artifacts),
        exclusions=sorted(exclusions), finalize_log_exclusion='Runtime progress only; all mathematical verification is frozen in evidence/',
        source_freeze_sha256=sha(R / 'SOURCE_FREEZE.json'),
        verification_sha256=sha(R / 'verification.json'), report_sha256=sha(R / 'REPORT.md'),
        recorded_utc=datetime.now(timezone.utc).isoformat())
    save(R / 'FINAL_REVIEW_FREEZE.json', freeze)
    save(R / 'artifact-sha256.json', {p: d['sha256'] for p, d in artifacts.items()})
    for p, d in artifacts.items():
        assert sha(R / p) == d['sha256'] and (R / p).stat().st_size == d['bytes']
    print('FINAL PASS:', len(artifacts), 'frozen artifacts;', len(final),
          'unchanged readonly hashes;', sha(R / 'FINAL_REVIEW_FREEZE.json'), flush=True)


if __name__ == '__main__':
    main()
