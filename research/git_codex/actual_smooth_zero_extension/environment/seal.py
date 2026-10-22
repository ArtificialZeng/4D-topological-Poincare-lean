#!/usr/bin/env python3
"""Seal only new exclusive scope source/evidence for the leader's host commit."""
import hashlib,json,pathlib
r=pathlib.Path(__file__).resolve().parent.parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
read=lambda p:json.loads(p.read_text())
v=read(r/'FINAL_VERIFICATION.json');a=v['accounting'];bindings=read(r/'OBJECT_BINDINGS.json')
report=f'''# Actual smooth zero extension on the SAME full complex lens

Status: PROVED for the frozen conditional `smoothZeroExtensionTarget` and its
fully expanded raw consumer. Integer zero and a genuine smooth native germ are
EXPLICIT intermediate inputs. Integer zero is NOT produced in this scope.
The theorem derives a smooth nowhere-zero normal quotient section on an OPEN
neighborhood of the ENTIRE original complexLens and preserves the given normal
quotient germ on a PRODUCED OPEN neighborhood of its ENTIRE physical frontier.

Human contract6df42627b5c5e63d0074eb81f4710426f829e5e1; new exclusive scope
`research/git_codex/actual_smooth_zero_extension`. All old sealed source/evidence
bytes were preserved. The prior boundary-germ packet's supplied host commit is
de9085258fd426b18f2e9a7e8a628b9b7a6732de. No Git was used to inspect or change it.
No new models/subagents, UI, foreign writes, push, bank rebuild or broad object
census occurred. Two predecessor manifest hashes and all341 entries are verified.

## Precisely frozen input/output choice

`source/SmoothZeroExtensionTarget.lean` compiled official435 BEFORE Core and was
frozen in TARGET_FREEZE.json. SHA256:
`{v['target_sha256']}`.

Namespace `Poincare4D.ActualSmoothZeroExtension`. The general original smooth
map d:complex->X, SAME full complexLens, SAME topological sameSourceDiskHomeo e,
actual sigma, and SAME supplied ActualIntegerFramingData D are retained.
D.coordinates supplies the genuine smooth normal coordinates near the lens.
No Boundaryless on ambient X/W, no smoothness of e or circleFrontier, no
nearest-point map or derivative of a mere homeomorphism is introduced.

Before Core, the task's allowed alternatives were frozen as follows:

* The native germ u is smooth on an actual OPEN U containing EVERY physical
  frontier point, with nonzero normal quotient throughout U.
* EXACT boundary matching is input: mk(u(boundaryBase(sameSourceDiskHomeo e) w))
  equals sigma.value w for EVERY w:Circle.
* integerWinding D.loop=0 is an explicit intermediate input. No existing continuous
  or smooth whole-disk extension is a raw input.
* Equality preserved on the produced OPEN frontier room is QUOTIENT equality,
  mk(v z)=mk(u z). Equality of arbitrary tangential native representatives is
  neither needed nor claimed. It preserves all original corner/middle normal
  values whenever the input germ has those values.

The output is an OPEN Omega containing the ENTIRE complexLens, an actual smooth
native lift v with nowhere-zero quotient everywhere on Omega, and an OPEN V
containing EVERY physical frontier point, V subset U intersection Omega, on which
mk(v)=mk(u) exactly. This is stronger than pointwise equality just on the boundary.

`source/ExactSmoothZeroConsumer.lean` repeats the FULL original raw telescope and
conclusion. exact_raw_smooth_zero_extension compiled without warnings:
build/ExactSmoothZeroConsumer-001.json. It has no extension-success premise.
The main theorem is smoothZeroExtensionTarget_holds in
source/ActualSmoothZeroExtension.lean, receipt ActualSmoothZeroExtension-001.json.

## Real proved mathematical route

1. ContinuousCollarAdjustment.complex_closed_extension constructs a genuine
   continuous complex ambient extension of data on a closed set by real and
   imaginary Tietze extensions. compact_coefficient_margin derives a positive
   uniform margin from compactness and the actual nonzero coefficients.
2. continuous_germ_ambient_extension chooses an OPEN boundary room with closure
   inside the given germ room, then extends the actual continuous germ from that
   CLOSED collar to the ambient source. No radial/nearest-point construction or
   arbitrary disk comparison is declared smooth.
3. continuous_collar_adjustment is the missing actual leaf, now PROVED. Given the
   internally produced nonzero continuous disk coefficient f and actual germ g,
   it extends f ambiently, produces a positive compact margin delta, and extends
   g from a smaller closed collar. On a genuine open neighborhood where the two
   ambient functions are delta-close, Urysohn's lemma constructs a continuous
   real cutoff in[0,1], one on the closure of a further OPEN whole-boundary room
   and zero off that close neighborhood. The literal convex splice is globally
   continuous, equals g on that CLOSED collar, and remains nonzero on the ENTIRE
   compact disk by the actual margin. This leaf is not an axiom or final premise.
4. ActualZeroCoefficient.actual_zero_continuous_coefficient USES
   ActualIntegerFraming.actual_extension_iff_integer_zero to produce the original
   continuous nonzero normal quotient extension from the explicit integer-zero
   input. The actual supplied D.diskCoordinates gives continuous nonzero scalar
   coefficients. circleFrontier_surjective + the literal boundary equality proves
   coefficient equality to originalCoefficient D.coordinates u at EVERY physical
   frontier point, including both vertices and both branches. The real-linear
   coordinate map proves nonvanishing; no favorable replacement frame is chosen.
   fullLens_compact uses e only topologically to transport compactness.
5. ActualRelativeZeroSmoothing.relative_smooth_nonzero_coefficient feeds the
   PRODUCED collar-adjusted continuous extension into the existing C1
   smooth_relative_approximation. The fixed closed set is the CLOSURE of the
   produced OPEN boundary room. Another actual compact margin controls the
   approximation on the full disk. The output h is globally C∞, nonzero on the
   entire complexLens, and EXACTLY the original germ coefficient on that closed
   collar. actual_zero_smooth_relative_coefficient specializes this to the SAME
   d/e/sigma/D/u and true open coordinate/germ room intersection.
6. ActualSmoothZeroExtension reconstructs the native lift in the SAME D frame:

       v(z)=Re(h(z))•D.coordinates.frame 0 z+Im(h(z))•frame 1 z.

   The sealed nativeFromCoefficient_smoothAt proof supplies actual native tangent
   bundle smoothness, not a coordinate-only surrogate. Its literal quotient
   coordinate is h. Omega=coordinates.room.omega intersect {{z | h(z)!=0}} is
   OPEN and contains the WHOLE lens. Native quotient nonvanishing follows from
   coordinate injectivity. The supplied germ's nonzero quotient and exact closed
   collar equality show that the produced OPEN V lies in Omega. Coordinate
   injectivity proves mk(v)=mk(u) at EVERY point of V. All values originally
   preserved by the input germ therefore remain preserved in the normal quotient.

## Actual checkpoints / kernel and safety evidence

| Actual mathematical checkpoint | Successful gate receipt | Declarations |
| --- | --- | ---: |
| Real continuous collar adjustment + integer-derived continuous disk coefficient | AuditZeroCP1-001.json |14 |
| Actual full-disk relative smooth coefficient, fixed CLOSED collar | AuditZeroCP2-001.json |16 |
| Native full-lens nonzero OPEN room + exact raw consumer | AuditZeroCP3-001.json |18 |

The final all-owned gate covers ALL six proof modules and ALL three gate modules
by module origin, with no private/generated exclusions. Counts:18 total,
{v['private_declarations']} private,{v['generated_internal_declarations']} generated/internal.
All gates introduce zero constants. collectAxioms permits only
propext/Classical.choice/Quot.sound transitively and rejects sorryAx/new owned
axioms. Every owned constant is also checked for unsafe, partial and implementedBy.
The final raw consumer passes that recursive check as well.

Official Lean4.35.0 binary/version/hash and the actual inherited LEAN_PATH are
pinned under environment/. Each actual build has source-before/after hashes,
immutable failed/successful source snapshots, raw streaming logs, environment
snapshots, and successful object hashes. The live watchdog enforces240 seconds
and5GiB RSS, checks every0.25s and fails closed. {a['attempts']} real attempts:
{a['successful']} exit0,{a['failed']} failed,{a['watchdog_failures']} watchdog failures;
peak RSS {a['peak_rss_bytes']} bytes. EVERY failure and warning-bearing source/log
remains preserved. The failed collar attempt exposed a set-membership unfolding;
its correction adds the real distance goal. A successful coefficient attempt's
obsolete library lemma warning was corrected; its original receipt/log is kept.
All CURRENT proof/target/gate builds have zero warnings.

SUPPLIERS.json binds13 DIRECT named true APIs with exact source/object/selected
successful receipt/log hashes and source/receipt/log snapshots. Relative smoothing
is marked ACTUALLY APPLIED. OBJECT_BINDINGS.json binds every CURRENT owned source,
object, receipt and log. FINAL_VERIFICATION.json verifies frozen-target ordering,
official compiler, all attempts and snapshots, module-origin coverage, gates,
current warnings, supplier pins, and341 predecessor manifest entries. No broad
bank build or hash sweep occurred.

## Honest remaining DAG

The selected frozen EXACT-BOUNDARY variant is complete; no proof leaf remains in
that proposition. It is intentionally conditional on the transparent zero
obstruction and actual native smooth germ inputs. Root/allinteger lanes still
own production of integerWinding D.loop=0 for the actual prescribed section.
This scope does not prove zero framing or an unconditional nonzero extension.

The preceding smooth boundary-germ packet produces a nonzero homotopy from its
original sigma to the new smooth germ, stationary on original anchors. It does
not in general give exact equality to that original sigma on the whole frontier.
This packet's raw hb input is EXACT boundary equality and is not silently
satisfied by that homotopy. To use the preceding packet directly, either use the
actual boundary section of its smooth germ with matching integer data/zero, or
prove the genuine homotopy transfer of zero/extension. A consumer accepting only
that nonzero homotopy and the original D's zero is NOT exported here. The TASK
explicitly allowed exact-boundary OR homotopy alternatives; exact-boundary was
chosen and frozen before Core, with quotient equality on the output collar.

After the actual zero and matching-germ inputs are assembled, the proved theorem
supplies the FULL-disk smooth nowhere-zero first normal quotient column and its
preserved open boundary germ. Prescribed framing completion, framed thickening,
fixed-radius tube matching, Whitney moves, embeddedness, DET and the original
four-dimensional topological Poincare theorem remain separate. No claim of any
of those results is made.

HOST_COMMIT_FILES.txt lists only this new scope. MANIFEST.json hashes every listed
source/evidence file except itself. Binary objects are excluded from host files
and pinned by true current hashes. Sealed predecessors are preservation inputs,
never rewritten. Root handles host commit; no ordinary review wait is required.
'''
(r/'REPORT.md').write_text(report)
(r/'HANDOFF.md').write_text('''# Actual smooth zero-extension handoff

FROZEN EXACT-BOUNDARY CONDITIONAL TARGET PROVED. Integer zero remains an explicit
input and was actually used through actual_extension_iff_integer_zero. The
continuous collar adjustment is PROVED, then relative smoothing is actually
applied. No continuous/smooth full-disk extension is a final raw input.

Namespace Poincare4D.ActualSmoothZeroExtension:
* ContinuousCollarAdjustment.continuous_collar_adjustment
* ActualZeroCoefficient.actual_zero_continuous_coefficient
* ActualRelativeZeroSmoothing.actual_zero_smooth_relative_coefficient
* ActualSmoothZeroExtension.smoothZeroExtensionTarget_holds
* ExactSmoothZeroConsumer.exact_raw_smooth_zero_extension

Output: SAME full complexLens lies in an actual OPEN nonzero normal-section room;
the native lift is smooth there in SAME D.coordinates. Quotient equality with
the input germ holds on a PRODUCED OPEN neighborhood of the ENTIRE physical
frontier, preserving all its original anchor values. Native representative
identity is not claimed. e/circleFrontier are only used continuously/topologically.

Official435 checkpoints14 ->16 ->18, all-owned std3/safety, six proof modules,
three zero-constant gates, private0/generated2, current warnings0. All341
predecessor manifest entries unchanged. All11 attempts, including the failure and
warning-bearing successful history, are preserved. See FINAL_VERIFICATION.json,
OBJECT_BINDINGS.json, SUPPLIERS.json, RECEIPTS.json and REPORT.md.

Residual: root/allinteger still must produce actual zero. Input boundary matching
is EXACT sigma equality. Prior ambient-germ packet gives only a nonzero homotopy
to its original sigma; do not silently treat that as exact equality. Either choose
its actual germ boundary section and supply matching zero data, or prove genuine
homotopy transfer. This packet does not export the homotopy-only variant. This
exact-boundary choice was allowed by TASK and frozen before Core. Framing
completion/thickening/Whitney moves/embeddedness/DET/Poincare remain separate.
No Git/models/UI/foreign writes; root commits without ordinary review wait.
''')
pins={f:sha(r/f) for f in ('TARGET_FREEZE.json','OBJECT_BINDINGS.json','RECEIPTS.json','SUPPLIERS.json','FINAL_VERIFICATION.json','RUN_ACCOUNTING.json')}
(r/'RECEIPT.md').write_text('# Actual smooth zero-extension receipt\n\n'+
 'Conditional exact-boundary raw target and FULL expanded consumer:official435 PASS.\n'+
 'Integer zero is explicit INPUT, not produced.\n'+
 'Main:build/ActualSmoothZeroExtension-001.json.\n'+
 'Raw:build/ExactSmoothZeroConsumer-001.json.\n'+
 'std3/safety:build/AuditZeroCP3-001.json;18 constants,6 proof modules,3 zero-constant gates.\n'+
 'Checkpoints14 ->16 ->18. All341 predecessor manifest entries preserved.\n\n'+
 '\n'.join(f'{f}: `{h}`' for f,h in pins.items())+'\n\n'+
 'Residual:actual zero and matching germ inputs; homotopy-only integration; framing/thickening/DET/Poincare.\n')
files={p.relative_to(r).as_posix() for p in r.rglob('*') if p.is_file() and 'objects' not in p.relative_to(r).parts and '__pycache__' not in p.parts}
files|={'HOST_COMMIT_FILES.txt','MANIFEST.json'}
worktree=pathlib.Path('/Users/zeng/Lean4D-worktrees/codex-4')
(r/'HOST_COMMIT_FILES.txt').write_text('\n'.join((r/p).relative_to(worktree).as_posix() for p in sorted(files))+'\n')
m={p:sha(r/p) for p in sorted(files) if p!='MANIFEST.json'}
(r/'MANIFEST.json').write_text(json.dumps(m,indent=2)+'\n')
for p,h in m.items():assert sha(r/p)==h
print(json.dumps(dict(host_files=len(files),manifest_entries=len(m),manifest_sha256=sha(r/'MANIFEST.json'),receipt_sha256=sha(r/'RECEIPT.md'),report_sha256=sha(r/'REPORT.md'),all_owned=v['all_owned_declarations']),indent=2))
