#!/usr/bin/env python3
"""Write continuation-only handoff and source/evidence inventory; never touch sealed parent."""
import hashlib,json,pathlib,datetime
r=pathlib.Path(__file__).resolve().parent.parent
read=lambda p:json.loads(p.read_text())
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
v=read(r/'FINAL_VERIFICATION.json');a=v['accounting'];b=read(r/'OBJECT_BINDINGS.json')
report=f'''# SAME-D′ middle coefficient, all-anchor germ, and actual boundary germ

Status: PROVED for all THREE immutable continuation targets AND the unchanged
original `smoothPrescribedBoundaryGermTarget`. This is a boundary-neighborhood
result; no full-disk nonzero extension, integer-zero certificate, framing
completion, Whitney move, DET or original Poincare theorem is claimed.

Human contract 0c65b787248a19a7c039bd1de8718d85e7253ff0 resumes the exclusive
CLI4 writer lease in `actual_smooth_prescribed_boundary_germ`. All new files are
under its `middle_continuation/` subdirectory. The sealed parent remains intact:
{v['previous_manifest_entries_preserved']} previous manifest entries verified,
MANIFEST SHA256 `{v['previous_manifest_sha256']}`. Prior host commit was supplied
as499a2394c32ee41b97449e50cd46f808c63be6ed; no Git was used to inspect or alter it.
No models/subagents, UI, push, foreign writes or dependency bank rebuild occurred.

## Immutable targets and exact raw consumers

`source/MiddleGermNextTarget.lean` is byte-identical to the compiled desk SPEC
bc433cd5b25992c308674599627ca08d69463a63. It compiled official435 before the first
Core attempt. SHA256 `{v['new_frozen_target_sha256']}` is frozen in TARGET_FREEZE.json.
The original parent `source/SmoothPrescribedGermTarget.lean` remains unchanged:
`{v['old_frozen_target_sha256']}`.

All proof APIs below are in `Poincare4D.ActualSmoothPrescribedBoundaryGerm`.
The three original targets stay in `ActualMiddleGermNextSpec`; the original full
boundary-germ target stays in `ActualZeroFramingNextSpec`. No telescope or
conclusion was weakened. ExactMiddleGermConsumers.lean explicitly repeats the
FOUR complete raw telescopes and conclusions, compiled without warnings:

* exact_raw_middleCurveCoefficientTarget
* exact_raw_middleScalarStripTarget
* exact_raw_allAnchorCoefficientGermTarget
* exact_raw_smoothPrescribedBoundaryGermTarget

Current raw consumer receipt: `{pathlib.Path(b['ExactMiddleGermConsumers']['receipt']).name}`.
Current original full proof receipt: `{pathlib.Path(b['ActualSmoothBoundaryGerm']['receipt']).name}`.
The unchanged old raw SPEC retains its two documented unused-binder warnings.
Every current continuation source and gate compiled with zero warnings. The first
expanded consumer attempt preserved those unused-binder warnings; its later header
suppresses that stylistic linter while preserving every raw binder and conclusion.

## Actual source-faithful proofs

1. CurveNativeCoefficients.coefficient_along_curve_smoothAt generalizes the source
   dimension correctly. A native curve over its ACTUAL source curve enters the
   genuine native pullback via Bundle.contMDiffAt_totalSpace. Its fiber chart is
   the actual native tangent chart. nativeQuotient_contMDiff and the supplied
   coordinates.smooth.1 forward map then produce smooth scalar coefficients.
   No nonexistent two-dimensional native field or smooth off-edge tangent cast
   is used.
2. ActualMiddleCoefficients uses G.boundary_value + beta_edge_value to prove
   B′.beta(edgeSource side t)=edgeBase E side t on the actual open time interval.
   It consumes the previously proved middleNative_smooth for BOTH original
   selected branches. middleCurveCoefficientTarget_holds proves C∞ in the SAME
   given D′.coordinates plus exact original prescribed values on the closed
   retained middle arcs, using prescribed_middle_anchor and coordinate_restrict.
3. ActualMiddleScalarStrips.middleScalarStripTarget_holds extends ONLY that scalar
   coefficient by physical x projection to the ambient open strip 0<x<1. Its
   lower and upper restrictions retain the exact given D′ values.
4. OpenCornerCoefficientRooms produces actual OPEN corner rooms for each fixed
   corner coefficient function. It intersects the genuine old/new equality room,
   the actual source corner patch/interior K, and the same coordinate room.
   The native inverse-chart smoothness and actual equality germs prove C∞ at
   EVERY point of this open room. This repairs a subtle issue in the SPEC route:
   Mathlib contMDiffAt_iff_contMDiffOn_nhds explicitly excludes C∞. We do NOT
   infer a smooth open neighborhood merely from smoothness at one point.
5. SeparatedAnchorGlue proves four explicit OPEN windows pairwise disjoint for
   0<rho<=1/4: x<rho/4; x>1-rho/4; rho/2<x<1-rho/2 with y<x(1-x)/3;
   and the same middle time band with 2*x(1-x)/3<y. It proves local smoothness
   of the actual finite selected scalar function through eventual equality on
   each open room, with zero junk outside their union.
   ActualAllAnchorGerm.allAnchorCoefficientGermTarget_holds applies this to the
   two PRODUCED corner rooms and two PRODUCED middle strips. It covers both
   incident branches at both vertices and every original closed middle anchor.
   The result is ONE smooth scalar germ matching ALL original prescribed values.
6. ActualRelativeCoefficient.actual_relative_smooth_coefficient genuinely APPLIES
   smooth_relative_approximation. Its closed anchor set is the actual image of
   prescribedAnchor under frontierBase_isClosedEmbedding. Inputs are the
   produced open germ, already produced continuous extension, and actual positive
   uniform margin. The output is a GLOBAL C∞ coefficient h, exactly fixed on all
   anchors, with dist(h(frontierBase p),prescribedCoefficient p)<delta and
   2*delta<=norm(prescribedCoefficient p) on every physical frontier point.
7. NativeCoefficientReconstruction uses the SAME supplied native frame:
   u(z)=Re(h(z))•D′.coordinates.frame 0 z+Im(h(z))•frame 1 z.
   Pullback section addition/scalar multiplication and nativeLift prove actual
   tangent-bundle smoothness. The actual basis coefficient is exactly h(z).
8. ActualSmoothBoundaryGerm.smoothPrescribedBoundaryGermTarget_holds constructs
   Omega=coordinates.room.omega ∩ {{z | h(z) != 0}}, an OPEN set containing the
   ENTIRE physical frontier. Its native quotient section is nonzero everywhere
   on Omega. Let L_p be the supplied real-linear diskCoordinates fiber map.
   The explicit same-fiber homotopy is

       H(t,p) = L_p.symm((1-t) • prescribedCoefficient(p) + t • h(frontierBase p)).

   Joint continuity comes from the ACTUAL trivialization inverse and continuous
   physical frontier map. coefficient_segment_nonzero uses the produced uniform
   margin to prove nonzero for EVERY t,p. Linear-coordinate injectivity gives
   both literal endpoint equations and stationarity at EVERY original anchor.
   No integer zero or favorable replacement frame is introduced.

## Actual checkpoints and all-owned gate

| Mathematical checkpoint | Real receipt | Owned declarations |
| --- | --- | ---: |
| Generic native quotient coefficient along actual curves | AuditMiddleNativeCP1-001.json | 78 |
| Actual SAME-D′ middle smoothness and literal original values | AuditMiddleCurveCP2-001.json | 85 |
| Scalar strips + OPEN corner rooms + ONE complete anchor germ | AuditAnchorGermCP3-001.json | 104 |
| Original full boundary germ + all FOUR expanded raw consumers | AuditMiddleGermFinal-001.json | {v['all_owned_declarations']} |

The final gate covers ALL {v['owned_modules']} old+new proof modules, ALL seven
old+new gate modules, and every declaration selected by OWNED MODULE ORIGIN,
including private/generated declarations in other namespaces. There are
{v['private_declarations']} private and {v['generated_internal_declarations']}
generated/internal declarations. No exclusions. All gates introduce zero constants.
Only propext/Classical.choice/Quot.sound are permitted transitively. Owned axioms,
sorryAx, unsafe, partial, and implementedBy are rejected. Full target and raw
consumers pass the same recursive check; no conditional success wrapper is used.

Official binary/version/hash and the exact inherited LEAN_PATH are pinned under
`environment/`. Each build enforces 240s and5GiB watchdog limits, polling actual
RSS every0.25s and failing closed. Continuation: {a['new_attempts']} real attempts,
{a['new_successes']} successful, {a['new_failures']} failed,
{a['new_watchdog_failures']} watchdog failures; peak RSS {a['new_peak_rss_bytes']} bytes.
All {a['all_attempts']} old+new attempts are bound in RECEIPTS.json, including ALL
failed source snapshots, raw logs, immutable environment snapshots and receipts.
Failures concerned subtype/source instances, inherited imports/section binders,
physical Bool branch normalization and gluing elaboration; none was replaced by
an assumed desired output. Current proofs and gates have zero warnings.

SUPPLIERS.json binds eleven DIRECT named true APIs with source/object/successful
receipt/log hashes and exact source/receipt/log copies. The parent already binds
its22 direct suppliers; those sealed bytes remain unchanged. The C1 relative
approximation is now APPLIED. No broad dependency census or bank rebuild occurred.
OBJECT_BINDINGS.json binds every old+new owned source/object/current success.
FINAL_VERIFICATION.json checks the frozen targets, all prior manifest bytes,
all attempts, current warnings, exact owned-module coverage and gate counts.

## Honest remaining DAG

There is NO remaining proof leaf in the three dispatched continuation targets or
the original supplied-input boundary-germ target. These retain the frozen
B/B′/theta/room/G/e/he/D′ inputs. In particular G and the supplied D′ are INPUTS
of those original contracts; their external production is not claimed here.
No smoothness of arbitrary e or circleFrontier, Boundaryless ambient X/W,
integer-zero assumption, or whole-disk nonzero output was added.

Still outside what has been proved here:

* Produce/assemble the original geometric insertion inputs G and native data in
  their separate assigned lanes; this packet consumes exactly their frozen APIs.
* Prove the required integer/relative Euler zero statement when needed. This
  packet neither assumes nor proves it and adds no winding/zero-framing result.
* Extend a nowhere-zero first column over the FULL disk from appropriate zero
  obstruction data; the boundary neighborhood Omega need not cover its interior.
* Complete prescribed framing, thickening/tube matching, actual Whitney moves,
  embeddedness, DET and the original four-dimensional topological Poincare theorem.

HOST_COMMIT_FILES.txt lists ONLY the new continuation files. MANIFEST.json hashes
all listed source/evidence files except itself. Binary objects are excluded from
host files and bound by their true current hashes. The parent manifest is a
preservation input, not rewritten or recursively resealed. Root handles host commit;
there is no ordinary review wait, new dispatch or request for another model.
'''
(r/'REPORT.md').write_text(report)
(r/'HANDOFF.md').write_text('''# Completed middle-coefficient / actual boundary-germ handoff

All THREE frozen continuation consumers and the ORIGINAL unchanged boundary-germ
target are proved. New proof namespace:
`Poincare4D.ActualSmoothPrescribedBoundaryGerm`.

Primary exports:
* ActualMiddleCoefficients.middleCurveCoefficientTarget_holds
* ActualMiddleScalarStrips.middleScalarStripTarget_holds
* ActualAllAnchorGerm.allAnchorCoefficientGermTarget_holds
* ActualRelativeCoefficient.actual_relative_smooth_coefficient
* ActualSmoothBoundaryGerm.smoothPrescribedBoundaryGermTarget_holds
* ExactMiddleGermConsumers: FOUR fully expanded exact_raw_* consumers.

Official435 compiled; all-owned125 std3/safety, including every old+new module,
private/generated constants and old+new gates. Checkpoint history78 ->85 ->104 ->125.
Current continuation warnings0. All failures preserved. Parent196 manifest entries
and original frozen target byte-identical. See FINAL_VERIFICATION.json,
OBJECT_BINDINGS.json, RECEIPTS.json and REPORT.md for exact bindings.

Explicit open corner rooms are proved geometrically; C∞ at a point was not
mistaken for C∞ on a neighborhood. SAME supplied D′ frame, actual source and
G retained. Actual uniform-margin approximation and explicit nonzero same-fiber
homotopy fix ALL original corner/middle anchors.

Residual: production/assembly of G and supplied geometric inputs in other lanes,
integer/relative Euler zero, full-disk nowhere-zero extension, framing completion,
thickening/tube matching, Whitney moves, embeddedness, DET, original theorem.
No integer zero, Boundaryless, circle/e smoothness, new success premise or full
original-theorem claim. Root commits; no Git/models/UI/foreign writes occurred.
''')
pins={f:sha(r/f) for f in ('TARGET_FREEZE.json','OBJECT_BINDINGS.json','RECEIPTS.json','SUPPLIERS.json','FINAL_VERIFICATION.json','RUN_ACCOUNTING.json')}
(r/'RECEIPT.md').write_text('# Exact completed packet receipt\n\n'+
 'Original boundary-germ and all three continuation targets: official435 PASS.\n'+
 'Final all-owned std3/safety:125 constants;22 proof modules;7 zero-constant gates.\n'+
 'Expanded consumers:build/ExactMiddleGermConsumers-002.json.\n'+
 'Full original target:build/ActualSmoothBoundaryGerm-001.json.\n'+
 'Final gate:build/AuditMiddleGermFinal-001.json.\n\n'+
 '\n'.join(f'{f}: `{h}`' for f,h in pins.items())+'\n\n'+
 'Full-disk nonzero extension, integer zero, DET and original Poincare theorem remain unproved here.\n')
files={p.relative_to(r).as_posix() for p in r.rglob('*') if p.is_file() and 'objects' not in p.relative_to(r).parts and '__pycache__' not in p.parts}
files|={'HOST_COMMIT_FILES.txt','MANIFEST.json'}
worktree=pathlib.Path('/Users/zeng/Lean4D-worktrees/codex-4')
(r/'HOST_COMMIT_FILES.txt').write_text('\n'.join((r/p).relative_to(worktree).as_posix() for p in sorted(files))+'\n')
manifest={p:sha(r/p) for p in sorted(files) if p!='MANIFEST.json'}
(r/'MANIFEST.json').write_text(json.dumps(manifest,indent=2)+'\n')
for p,h in manifest.items():assert sha(r/p)==h
print(json.dumps(dict(host_files=len(files),manifest_entries=len(manifest),manifest_sha256=sha(r/'MANIFEST.json'),receipt_sha256=sha(r/'RECEIPT.md'),report_sha256=sha(r/'REPORT.md'),all_owned=v['all_owned_declarations']),indent=2))
