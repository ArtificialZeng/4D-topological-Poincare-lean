#!/usr/bin/env python3
"""Seal only this NEW exclusive proof scope for the leader's host commit."""
import hashlib,json,pathlib
r=pathlib.Path(__file__).resolve().parent.parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
read=lambda p:json.loads(p.read_text())
v=read(r/'FINAL_VERIFICATION.json');a=v['accounting']
report=f'''# Actual homotopy-to-smooth zero extension

Status: BOTH frozen targets PROVED, BOTH fully expanded raw consumers PROVED,
and a concrete original-G prescribed-anchor consumer PROVED. The missing transfer
from an actual nonzero boundary homotopy to the exact-boundary smooth extension
is discharged. The ORIGINAL integerWinding D.loop=0 remains an explicit upstream
input; zero of the NEW germ section is DERIVED internally, never a raw premise.
This is a conditional normal-section theorem, not a Whitney move/DET/Poincare claim.

Human contract1b6e503313015e5e242c5e0d29374c65b75f5266. NEW exclusive scope
`research/git_codex/actual_homotopy_zero_extension`. Predecessor smooth-zero packet
host seal was supplied as1434394cadd5bc0029562d12c3e4996c4abf8d16. All445 entries
of THREE predecessor manifests and those manifests' hashes are unchanged. No Git,
new models/subagents, UI, foreign writes, push, broad bank build or census occurred.

## Frozen exact source and actual raw consumers

`source/HomotopyZeroExtensionTarget.lean` contains the two unchanged mathematical
contracts: homotopyZeroExtensionTarget and anchoredHomotopyZeroExtensionTarget.
Current frozen SHA256 `{v['target_sha256']}`. Target-002 compiled official435 with
zero warnings BEFORE every Core attempt. TARGET_FREEZE.json binds its receipt.
The initial Target-001 had two stylistic warnings for an unused dependent time
binder. Its source/log/receipt and TARGET_FREEZE_INITIAL.json are preserved. The
ONLY pre-Core change was the header linter setting; verify.py checks the whole
initial and current sources differ by exactly that line. No telescope or
conclusion changed, and the final frozen source was never edited during Core.

Namespace `Poincare4D.ActualHomotopyZeroExtension`. The raw inputs retain SAME
smooth d, SAME full complexLens, SAME arbitrary original e/he and source
sameSourceDiskHomeo e, original sigma, original D, original zero and actual native
smooth u on an OPEN full-frontier room U. The REAL supplied H has type

    forall t:unitInterval, forall p:Frontier,
      DiskNormalQuotient d (frontierBase p).

Its total-space map (t,p) -> <frontierBase p,H t p> is jointly continuous; EVERY
class H t p is nonzero. Its literal endpoints are

    H 0 (circleFrontier e he w) = sigma.value w
    H 1 p = mk(u(frontierBase p)).

These are the actual source bases used by the previous smooth germ producer.
No smoothness of e/circleFrontier is assumed. No exact equality of the smooth
native germ to the original merely continuous sigma is required. No zero for the
new germ, desired full extension, new nullhomotopy or successful transport is input.
No Boundaryless hypothesis on ambient X/W is introduced.

Output: an OPEN Omega containing the ENTIRE complexLens, actual native smooth v
with nowhere-zero normal quotient throughout Omega, and a PRODUCED OPEN V
containing EVERY physical frontier point, V subset U intersection Omega, on which
mk(v z)=mk(u z) EXACTLY. The stationary-anchor target additionally takes ANY
A:Set Frontier with H t p=H 0 p for p in A and outputs

    mk(v(frontierBase p)) = H 0 p, for EVERY p in A.

It therefore preserves literal original classes, including corner/middle anchors,
while allowing the original section to be merely continuous away from them.

ExactHomotopyZeroConsumers.lean explicitly repeats BOTH FULL original raw
telescopes and conclusions. exact_raw_homotopy_zero_extension and
exact_raw_stationary_anchor_zero_extension compile in
build/ExactHomotopyZeroConsumers-002.json, warnings0.

## Actual new core proofs

1. HomotopyBoundarySection.nativeGermBoundarySection constructs a genuine
   ActualBoundarySection for the actual native germ. Its value is literally
   mk(u(boundaryBase(sameSourceDiskHomeo e) w)). Its continuous TOTAL-space
   section is derived by restricting the supplied joint H to t=1 and composing
   with the true continuous circleFrontier e he. The actual source-base identity
   is checked in NormalTotal; the endpoint h1 supplies literal fiber equality.
   Nonvanishing is derived from H's real nonzero endpoint. No arbitrary native
   tangent cast or off-edge section is declared smooth or continuous.
2. SameCoordinateSectionData.sectionCoordinateLoop reads a new actual prescribed
   section in the ORIGINAL supplied D.diskCoordinates. Continuity uses the true
   total-space section and original trivialization; coordinate_nonzero uses the
   genuine real-linear fiber equivalence. section_extension_iff_null APPLIES the
   sealed boundaryExtensionObstructionTarget_holds to this SAME trivialization.
   resectionIntegerData produces genuine IntegerLoopData via the actual
   integerLoopTarget_holds for the new loop. It retains D.coordinates,
   D.diskCoordinates, baseSet, linearity and coordinate_restrict LITERALLY.
   It does not choose a favorable new frame or assert zero.
3. FiberHomotopyZeroTransfer.coordinateFiberHomotopy constructs an ACTUAL
   ContinuousMap.Homotopy in Punctured between ORIGINAL D.loop and the NEW germ
   coordinate loop. Its map is

       (t,w) -> D.diskCoordinates(
         <frontierBase(circleFrontier e he w), H t (circleFrontier e he w)>).2.

   Joint continuity is obtained from supplied H + original disk trivialization;
   nonzero values are proved through its linear fiber coordinate map. map_zero
   uses the ORIGINAL D.loop_value and supplied sigma endpoint. map_one uses the
   actual native endpoint and nativeGermBoundarySection.value. All bases are
   literal original source points; only continuity of e/circleFrontier is used.
   winding_zero_of_actual_homotopy uses the PROVED integerWinding_null_iff,
   reverses this real homotopy, composes with the original nullhomotopy, and
   proves new zero. actual_germ_winding_zero is the exact original-D consumer:
   integerWinding(resectionIntegerData D sigma_u).loop=0 is DERIVED from the
   ORIGINAL integerWinding D.loop=0 and actual H.
4. ActualHomotopyZeroExtension.homotopyZeroExtensionTarget_holds now invokes the
   PREVIOUS proved smoothZeroExtensionTarget_holds with the PRODUCED sigma_u,
   PRODUCED integer data sharing SAME coordinates, literal mk(u)=sigma_u boundary
   equation, and DERIVED new zero. The preceding continuous collar adjustment,
   relative smoothing and native reconstruction are REUSED UNCHANGED; they are
   not rebuilt or replaced by a success assumption. The resulting V preserves
   the input smooth quotient germ on an actual OPEN whole-frontier neighborhood.
5. anchoredHomotopyZeroExtensionTarget_holds combines the produced open V equality
   with H 1 p=mk(u) and supplied stationarity H 1 p=H 0 p. This proves every
   stationary original anchor class is retained in the final full-lens section.
6. OriginalPrescribedHomotopyConsumer.original_G_prescribed_zero_extension is a
   concrete ADDITIONAL fully typed original-geometric consumer. It retains the
   original B/B′/theta/room/G/e/he/D′ telescope and explicit zero of
   D′.loop for the literal insertedSigma G e he. It ACTUALLY invokes the sealed
   smoothPrescribedBoundaryGermTarget_holds to PRODUCE native u, its open room,
   real H, endpoints and original anchor fixedness. It does not take those
   successes as new inputs. The new anchored homotopy target then produces v on
   an OPEN room of the ENTIRE complexLens, with

       mk(v(frontierBase p)) = mk(transportedPrescribedLift B B′ theta p)

   at EVERY original prescribedAnchor E p. This explicitly covers the original
   retained corner and middle anchors, not a generic relabeling. Zero for this
   actual literal D′ remains an explicit input; no identification with another
   author's allinteger zero instance is silently asserted.

## Real checkpoints and all-owned kernel/safety

| Actual checkpoint | Successful gate receipt | Owned declarations |
| --- | --- | ---: |
| Genuine native boundary section continuity + same-coordinate actual integer data | AuditHomotopyCP1-001.json |26 |
| Actual original-D punctured homotopy + DERIVED new-section winding zero | AuditHomotopyCP2-001.json |38 |
| Both full smooth extension targets/raw consumers + concrete original-G anchor consumer | AuditHomotopyCP3-001.json |43 |

ALL seven proof modules and ALL three gates are checked by MODULE ORIGIN,
including every private/generated declaration and declarations in other
namespaces. No exclusions. Counts43 total,{v['private_declarations']} private,
{v['generated_internal_declarations']} generated/internal. Every gate introduces
zero constants. Recursive collectAxioms permits ONLY propext/Classical.choice/
Quot.sound. sorryAx, new owned axioms, unsafe, partial and implementedBy are
rejected. Both fully expanded raw consumers and concrete original-G consumer
pass that same check. All CURRENT target/proof/gate builds have zero warnings.

Official Lean4.35.0 binary/version/hash and exact inherited LEAN_PATH are pinned
under environment/. Build receipts bind source-before/after, immutable source
snapshots, raw streaming logs, immutable environment snapshots and successful
objects. Per-build live watchdog:240s,5GiB,0.25s poll, fail closed.
{a['attempts']} actual attempts: {a['successful']} exit0,{a['failed']} failures,
{a['watchdog_failures']} watchdog failures; peak RSS {a['peak_rss_bytes']} bytes.
ALL failures and the initial style-warning target history are preserved. The
three failed attempts were actual total-space endpoint elaboration, an omitted
explicit point argument in the anchor proof, and a dependent raw-consumer compile
started before its failed parent had an object. The parent was corrected and
compiled before the raw consumer was retried. No failure was patched with a
new zero/extension premise. Current exact source/object/log/receipt hashes are
in OBJECT_BINDINGS.json; every attempt is in RECEIPTS.json.

SUPPLIERS.json binds10 DIRECT named true APIs, each with exact source/object/
selected successful receipt/log hashes and exact source/receipt/log copies.
The previous exact-boundary smooth extension and actual original-G boundary-germ
producer are marked ACTUALLY APPLIED. No broad dependency rebuild or hash sweep.
FINAL_VERIFICATION.json checks final freeze-before-Core ordering, initial header
history, official compiler, all attempt/snapshot hashes, current owned coverage,
all gates, current warnings, supplier pins and445 predecessor manifest entries.
RUN_BOUNDS.json sets the current run limit to1800s from17:57 to18:27UTC;
verification completed inside that limit.

## Exact honest remaining DAG

There is NO remaining mathematical leaf in either frozen homotopy extension
contract or its stationary-anchor variant. The predecessor's exact-boundary-only
integration gap is now closed. Original zero is still the transparent upstream
input; NEW germ-section zero is proved here from it. This packet does not produce
unconditional original integer zero, and it does not replace the root/allinteger
zero producer or C1's actual smooth-germ producer.

For the requested upcoming allinteger application, root must instantiate these
raw consumers with the SAME original d/e/he/sigma/D and its certified original
zero, plus C1's actual native smooth germ and jointly continuous same-base H.
The frozen endpoint at circleFrontier e he is exactly the intended interface;
no exact equality to an original continuous theta is required. A direct import
of that upcoming allinteger C1 packet or ZeroPrescribedMain is not claimed in
this scope: its application/export remains upstream assembly. The concrete
original-G/insertedSigma consumer above is already independently compiled and
uses the available previous genuine germ producer, with actual anchor values.

After upstream instantiation, the result supplies the smooth full-lens nonzero
normal quotient first column with the actual open frontier germ and original
stationary anchors retained. Prescribed framing completion, framed thickening,
physical fixed-radius tube matching, actual Whitney moves, embeddedness, DET,
and the original four-dimensional topological Poincare theorem remain separate.
No such completion, embedding or full-theorem claim is made.

HOST_COMMIT_FILES.txt lists only NEW scope files. MANIFEST.json hashes all listed
source/evidence files except itself. Binary objects are omitted from host files
and bound by true hashes. All previous manifests/source/evidence remain sealed
and untouched. Root handles host commit; no ordinary review wait or new dispatch.
'''
(r/'REPORT.md').write_text(report)
(r/'HANDOFF.md').write_text('''# Actual homotopy zero-extension handoff

BOTH FROZEN TARGETS COMPLETE: homotopyZeroExtensionTarget_holds and
anchoredHomotopyZeroExtensionTarget_holds, namespace
Poincare4D.ActualHomotopyZeroExtension. BOTH expanded exact raw consumers pass.
No equality of the smooth germ to original sigma away from anchors is input.
No desired zero/extension for the NEW section is input.

Core exports:
* HomotopyBoundarySection.nativeGermBoundarySection: true native quotient boundary
  section; total continuity DERIVED from the actual H endpoint at circleFrontier.
* SameCoordinateSectionData.resectionIntegerData: genuine new integer data retaining
  original D.coordinates/diskCoordinates and actual original source.
* FiberHomotopyZeroTransfer.coordinateFiberHomotopy / actual_germ_winding_zero:
  ACTUAL punctured homotopy and DERIVED new zero from ORIGINAL D.loop zero.
* ActualHomotopyZeroExtension: both full extension/anchor targets, reusing old
  exact-boundary collar/smoothing unchanged, preserving an OPEN whole-frontier germ.
* ExactHomotopyZeroConsumers: both FULL expanded original telescopes/conclusions.
* OriginalPrescribedHomotopyConsumer.original_G_prescribed_zero_extension:
  ACTUALLY consumes sealed original-G boundary-germ producer and retains literal
  transportedPrescribedLift classes on EVERY original prescribedAnchor E p.

Official435 checkpoints26 ->38 ->43; all-owned7 proof modules +3 zero-constant
 gates, private0/generated25, current warnings0. All445 predecessor manifest
entries unchanged. All14 actual attempts,3 failures and initial target style
warning history preserved. The final freeze preceded every Core attempt.
See REPORT.md, FINAL_VERIFICATION.json, OBJECT_BINDINGS.json, SUPPLIERS.json,
RECEIPTS.json and HOST_COMMIT_FILES.txt.

Residual: original zero remains supplied by root/allinteger; apply the raw theorem
to its SAME original data and C1's upcoming actual native smooth germ/H. This
scope does not claim direct compilation of that upcoming allinteger instantiation
or ZeroPrescribedMain. The mathematical homotopy-transfer gap IS closed and the
available original-G producer is concretely consumed. Framing/thickening/tube
matching/Whitney moves/embeddedness/DET/Poincare remain separate. No Git/models/
UI/foreign writes; root commits without ordinary review wait.
''')
pins={f:sha(r/f) for f in ('TARGET_FREEZE.json','OBJECT_BINDINGS.json','RECEIPTS.json','SUPPLIERS.json','FINAL_VERIFICATION.json','RUN_ACCOUNTING.json')}
(r/'RECEIPT.md').write_text('# Actual homotopy zero-extension receipt\n\n'+
 'BOTH frozen targets and FULL expanded raw consumers:official435 PASS.\n'+
 'Original zero explicit; NEW section zero actually DERIVED via actual fiberwise homotopy.\n'+
 'Main:build/ActualHomotopyZeroExtension-002.json.\n'+
 'Raw:build/ExactHomotopyZeroConsumers-002.json.\n'+
 'Concrete original-G:build/OriginalPrescribedHomotopyConsumer-001.json.\n'+
 'Final std3/safety:build/AuditHomotopyCP3-001.json;43 constants,7 proof modules,3 zero-constant gates.\n'+
 'Checkpoints26 ->38 ->43. All445 predecessor manifest entries preserved.\n\n'+
 '\n'.join(f'{f}: `{h}`' for f,h in pins.items())+'\n\n'+
 'Residual:upstream allinteger/C1 instantiation; framing/thickening/Whitney moves/DET/Poincare.\n')
files={p.relative_to(r).as_posix() for p in r.rglob('*') if p.is_file() and 'objects' not in p.relative_to(r).parts and '__pycache__' not in p.parts}
files|={'HOST_COMMIT_FILES.txt','MANIFEST.json'}
wt=pathlib.Path('/Users/zeng/Lean4D-worktrees/codex-4')
(r/'HOST_COMMIT_FILES.txt').write_text('\n'.join((r/p).relative_to(wt).as_posix() for p in sorted(files))+'\n')
m={p:sha(r/p) for p in sorted(files) if p!='MANIFEST.json'}
(r/'MANIFEST.json').write_text(json.dumps(m,indent=2)+'\n')
for p,h in m.items():assert sha(r/p)==h
print(json.dumps(dict(host_files=len(files),manifest_entries=len(m),manifest_sha256=sha(r/'MANIFEST.json'),receipt_sha256=sha(r/'RECEIPT.md'),report_sha256=sha(r/'REPORT.md'),all_owned=v['all_owned_declarations']),indent=2))
