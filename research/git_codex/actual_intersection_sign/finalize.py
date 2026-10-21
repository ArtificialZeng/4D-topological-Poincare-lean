from pathlib import Path
from datetime import datetime,timezone
import hashlib,json,re
p=Path(__file__).resolve().parent
sha=lambda f:hashlib.sha256(f.read_bytes()).hexdigest()
stems=['ActualIntersectionSignTarget-001','ActualIntersectionSignAlgebra-003','ActualIntersectionSignDerivative-002','ActualIntersectionSignEuclideanTarget-001','ActualIntersectionSignEuclidean-003','ActualIntersectionSignConsumers-001','AuditActualIntersectionSign-001']
receipts=[]
for stem in stems:
 r=json.loads((p/'build'/f'{stem}.json').read_text())
 n=r['module'];f=p/f'{n}.lean'
 assert r['exit_code']==0 and r['source_stable']
 assert sha(f)==r['source_sha256']==r['source_sha256_after']
 assert sha(Path(r['source_snapshot']))==r['source_sha256']==r['source_snapshot_sha256']
 assert sha(Path(r['log_path']))==r['log_sha256']
 assert sha(Path(r['olean_path']))==r['olean_sha256']
 assert sha(p/'environment.json')==r['environment_sha256']
 assert not re.search(r'^.*\.lean:[0-9]+:[0-9]+: (?:warning|error):',Path(r['log_path']).read_text(),re.MULTILINE)
 receipts.append({'module':n,'receipt':str(p/'build'/f'{stem}.json'),'source_sha256':r['source_sha256'],'olean_sha256':r['olean_sha256'],'seconds':r['seconds'],'warnings':0})
log=(p/'build/AuditActualIntersectionSign-001.log').read_text()
assert 'UNIQUE_ALL_OWNED_PRIVATE_GENERATED_STD3_SAFETY_PASS' in log
count=int(re.search(r'^COUNT\t([0-9]+)$',log,re.MULTILINE).group(1))
(p/'TARGET_FREEZE.json').write_text(json.dumps({'raw_target_modules':{'ActualIntersectionSignTarget.lean':sha(p/'ActualIntersectionSignTarget.lean'),'ActualIntersectionSignEuclideanTarget.lean':sha(p/'ActualIntersectionSignEuclideanTarget.lean')},'raw_targets':['Poincare4D.ActualIntersectionSign.localSignAlgebraTarget','Poincare4D.ActualIntersectionSign.localSheetDifferenceTarget','Poincare4D.ActualIntersectionSign.euclideanSheetDifferenceTarget'],'each_target_compiled_before_its_proof':True,'source_stable_through_final_gate':True},indent=2)+'\n')
v={'task':'ACTUAL-INTERSECTION-SIGN','status':'ACTUAL_LOCAL_SIGN_AND_EUCLIDEAN_DERIVATIVE_AUTHOR_COMPILED_STD3_SAFETY_PASS','verified_at':datetime.now(timezone.utc).isoformat(),'mathematical_author':'Codex','full_bounded_task_proved':True,'original_freedman_theorem_complete':False,'global_group_ring_identification_proved':False,'peer_semantic_review':'PENDING_ROOT','human_expert_review':'NOT_REVIEWED','all_owned_logical_declarations':count,'all_owned_private_generated_safety':'PASS','axiom_allowlist':['propext','Classical.choice','Quot.sound'],'compiled_receipts':receipts,'main_theorems':['Poincare4D.ActualIntersectionSign.localSignAlgebraTarget_holds','Poincare4D.ActualIntersectionSign.localSheetDifferenceTarget_holds','Poincare4D.ActualIntersectionSign.euclideanSheetDifferenceTarget_holds','Poincare4D.ActualIntersectionSign.sheetDifference_hasStrictFDerivAt','Poincare4D.ActualIntersectionSign.actualEuclideanMeetingCoefficient'],'no_Boundaryless_assumption':True,'no_arbitrary_sign_assumption':True,'commit_sha':None,'commit_owner':'root','remaining':'Global actual oriented sheet/ambient chart comparison, whisker labels and geometric group-ring intersection/vanishing. Whitney null-homotopies, immersed/framed/embedded disks, DET and final cancellation remain unproved.'}
(p/'FINAL_VERIFICATION.json').write_text(json.dumps(v,indent=2)+'\n')
report=f'''# Actual local intersection signs and derivative consumer

The exact bounded task is **proved and author-compiled** on the official Lean 4.35.0 Release toolchain. Seven current modules compile with zero warnings. All **{count}** owned logical declarations, including private/generated ones, pass the executed module-provenance standard-three axiom/safety gate. Independent semantic acceptance remains pending root; the original Freedman theorem remains incomplete.

## The computed sign and orientation dependence

`jointMatrix A B` is the literal 4×4 matrix whose columns 0,1 are the columns of the actual first 4×2 derivative matrix A and whose columns 2,3 are those of B. `localSign A B : ℤ` is the integer cast of `SignType.sign (jointMatrix A B).det`. It is zero at a singular combined derivative; a nonzero determinant proves it is ±1. No arbitrary sign or desired sign certificate is an input.

`localSignAlgebraTarget_holds` proves:

- positive-determinant real ambient 4×4 changes preserve the sign;
- independent positive-determinant source 2×2 changes preserve the sign;
- reversing exactly one source orientation reverses the sign;
- exchanging two two-dimensional source planes preserves the sign (two column transpositions);
- `det[A,-B] = det[A,B]`, since negating the second whole two-plane contributes (-1)^2 = 1.

These are explicit coordinate/basis laws, not a new global orientation library. They apply with the stated positive-change hypotheses. In particular negating both vectors of a two-plane is orientation preserving and must not be confused with reversing its orientation.

## Actual ordinary and strict derivatives

`sheetDifference f g z = f(splitLeft z) - g(splitRight z)`, with the literal Fin4 split into the first and last two coordinates. `sheetDifference_hasFDerivAt` and `sheetDifference_hasStrictFDerivAt` are proved by the real chain and subtraction rules. `differenceDerivative_matrix` proves its actual derivative matrix is `J(A,-B)`, where A and B are computed by applying the supplied real derivatives to the actual standard basis vectors. `derivativeMatrix_det_ne_zero` obtains a left inverse from a real continuous-linear equivalence and takes its matrix; determinant nonvanishing is derived, not supplied.

`localSheetDifferenceTarget_holds` proves the exact ordinary derivative, the actual `fderiv` matrix identity, and invertibility ⇒ nonzero determinant with its computed ±1 sign. No global antitone, no manifold boundarylessness and no disk assumption is used.

## Direct original E2/E4 consumer

`E2 = EuclideanSpace ℝ (Fin 2)` and `E4 = EuclideanSpace ℝ (Fin 4)`. `euclideanSheetDifferenceTarget_holds` accepts actual Euclidean sheets f,g, their actual derivatives A,B and **the actual product difference derivative `(A.coprod (-B)).IsInvertible`**. The canonical split R4 ≃L E2×E2 and standard coordinate norm transport are constructed and proved. This derives the coordinate derivative's invertibility and the same exact determinant sign; there is no extra matrix rank/sign premise.

`actualEuclideanMeetingCoefficient` additionally consumes the actual meeting `f u = g v`. It proves the same coordinate difference map vanishes at that meeting and that the sign of its actual `fderiv` equals `localSign` and is ±1.

## Reuse and provenance

The bounded search found the canonical general `SardData.sign`, `MiddleWhitney.blockMat`, and private kernel/complement sign algebra. These do not export the exact two-sheet Fin4 difference derivative contract. This packet reuses Mathlib's actual determinant/sign/derivative APIs; `PRIMARY_SOURCES.json` records exact primary-code paths and hashes, actual compiler version, and the limited canonical search. It does not claim a separately compiled equivalence to the canonical blockMat definition.

Targets were compiled first and remain unchanged; all three frozen raw contracts have exact consumers. Failed compiler attempts/source snapshots are preserved. The derivative failures were coordinate projection elaboration and an overly aggressive ext tactic; the E2/E4 failures were a missing continuous prodCongr import and a reducible map projection. No unproved mathematical input or sorry was added. One failed elaboration printed Lean-generated sorry placeholders; the final accepted proof declarations are all checked by the executed axiom gate and have no such dependencies.

## Receipts and use

Use `ActualIntersectionSignConsumers` from the owned `objects/` bank and unchanged `environment.json`. It imports the three main exact contracts and the actual meeting consumer. `FINAL_VERIFICATION.json` lists all current receipt/source/object hashes; `TARGET_FREEZE.json` records the unchanged raw targets. `AuditActualIntersectionSign` checks all six proof/target modules by module provenance, including generated proofs of the split equivalence.

## Honest remaining geometry

This packet is the first actual **local** oriented intersection coefficient producer. It does not yet choose globally consistent sheet orientations/charts at every actual Morse-sphere meeting, identify those coefficients with the whiskered group-ring intersection form, or prove that actual group-ring sum vanishes. DS204 can pair same-label opposite signs once those inputs are constructed; this packet does not magically supply them. Exact Whitney-circle null-homotopy, immersed/framed/locally flat embedded Whitney disks, Whitney moves, DET, global handle cancellation and the final product theorem remain separate unfinished obligations.

No Git, new model process, other-scope write, account or provider change was performed. Root owns host commit and integration.
'''
(p/'REPORT.md').write_text(report)
(p/'HANDOFF.json').write_text(json.dumps({'task':v['task'],'status':v['status'],'main_theorems':v['main_theorems'],'receipt':'FINAL_VERIFICATION.json','manifest':'READY_FOR_COMMIT.json','commit_sha':None,'commit_owner':'root','remaining':v['remaining']},indent=2)+'\n')
root=p.parents[2]
files=sorted(x for x in p.rglob('*') if x.is_file() and 'objects' not in x.relative_to(p).parts and '__pycache__' not in x.relative_to(p).parts and x.name!='READY_FOR_COMMIT.json')
manifest={**v,'files':[str(x.relative_to(root)) for x in files]+[str((p/'READY_FOR_COMMIT.json').relative_to(root))],'file_sha256':{str(x.relative_to(root)):sha(x) for x in files}}
(p/'READY_FOR_COMMIT.json').write_text(json.dumps(manifest,indent=2)+'\n')
print('PACKAGED',len(files)+1,'files;',count,'owned logical declarations; all source/receipt/log/object hashes verified')
