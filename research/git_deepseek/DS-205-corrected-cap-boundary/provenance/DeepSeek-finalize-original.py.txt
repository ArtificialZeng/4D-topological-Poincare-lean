from pathlib import Path
import hashlib, json, re
from datetime import datetime, timezone
p=Path(__file__).resolve().parent
sha=lambda f: hashlib.sha256(f.read_bytes()).hexdigest()
mods={'GroupRingSignPairingTarget':'GroupRingSignPairingTarget-001','GroupRingSignPairing':'GroupRingSignPairing-002','GroupRingSignPairingConsumers':'GroupRingSignPairingConsumers-001','AuditGroupRingSignPairing':'AuditGroupRingSignPairing-001'}
receipts=[]
for n,stem in mods.items():
 r=json.loads((p/'build'/f'{stem}.json').read_text())
 assert r['exit_code']==0 and r['source_stable']
 assert sha(p/f'{n}.lean')==r['source_sha256']
 assert sha(Path(r['olean_path']))==r['olean_sha256']
 assert sha(p/'environment.json')==r['environment_sha256']
 log=Path(r['log_path']).read_text()
 assert not re.search(r'\berror:',log)
 warnings=len(re.findall(r'^.*\.lean:[0-9]+:[0-9]+: warning:',log, re.MULTILINE))
 assert warnings==(2 if n=='GroupRingSignPairingTarget' else 0)
 receipts.append({'module':n,'receipt':str(p/'build'/f'{stem}.json'),'source_sha256':r['source_sha256'],'olean_sha256':r['olean_sha256'],'seconds':r['seconds'],'warnings':warnings})
assert sha(p/'GroupRingSignPairingTarget.lean')=='50e5efa73a911fef2632df0b27d22363d9d48ead14873475f8e6c4ec22ffb566'
(p/'TARGET_FREEZE.json').write_text(json.dumps({'target':'Poincare4D.GroupRingSignPairingTargets.existsLabelPreservingOppositePairingTarget','source':'GroupRingSignPairingTarget.lean','sha256':sha(p/'GroupRingSignPairingTarget.lean'),'unchanged_from_original_DeepSeek_target':True,'receipt':'build/GroupRingSignPairingTarget-001.json'},indent=2)+'\n')
report='''# DS204: group-label-preserving opposite-sign pairing

Status: exact frozen raw contract **proved and compiled** on official Lean 4.35.0. Main, exact Consumers and Audit compile without warnings. The unchanged frozen Target has two harmless unused named implication-binder warnings (`hsign`, `hzero`), preserved in its original receipt. All six owned logical declarations pass the module-provenance census, covering private/generated declarations too if present; all transitive axiom dependencies are contained in `propext`, `Classical.choice`, `Quot.sound`. Unsafe, partial, owned axioms and implemented-by overrides are rejected by the executed gate.

## Authorship and preserved work

**DeepSeek mathematical design and draft; Codex compiler repair and verified export.** DeepSeek derived coefficientwise vanishing, applied DS097 finite pairing to each fiber, and drafted the sigma-fiber assembly. Original `scratch/MainProbe.lean` and `scratch/Probe.lean` remain unchanged. `provenance/DeepSeek-MainProbe-original.lean.txt` preserves the exact Main draft before repair, with its hash in `provenance/ORIGINAL.json`. DeepSeek's prior runner stopped at STEP_LIMIT, not authentication or quota; PID 98721 was absent before Codex editing.

Codex repaired Lean 4.35 finite-sum binder syntax, enabled classical decidability locally so finite subtype sums elaborate in statement types, renamed the sigma equivalence `tauSigma` to avoid a lexer issue, and replaced an ill-typed dependent second-projection congruence with sigma-constructor injectivity simplification. First compiled Main had an unused section Group-instance warning; moving the explicit raw instance binder onto the Main theorem removed it. Compiler receipts and source snapshots are preserved.

## Exact export

Import `GroupRingSignPairing` using this scope's `objects/` and unchanged `environment.json`.

`Poincare4D.GroupRingSignPairing.exists_label_preserving_opposite_pairing`

```lean
{I G : Type*} → [Fintype I] → [Group G] →
(label : I → G) → (sign : I → ℤ) →
(∀ i, sign i = 1 ∨ sign i = -1) →
(∑ i, Finsupp.single (label i) (sign i) = (0 : G →₀ ℤ)) →
∃ σ : I ≃ I, Function.Involutive σ ∧
  (∀ i, σ i ≠ i) ∧ (∀ i, label (σ i) = label i) ∧
  ∀ i, sign (σ i) = -sign i
```

Both the original frozen alias and separately expanded binders have exact consumers. No finite-group or nonempty-index assumption occurs. No per-label zero sums, cardinality equalities or pairing certificates occur among the inputs.

## Actual proof dependency

1. Evaluate the zero finitely-supported sum at each label.
2. Express that coefficient as the signed sum over the label fiber.
3. Transport the sum to the finite subtype `{i // label i = g}`.
4. Reuse `Poincare4D.OppositeSignPairing.exists_opposite_sign_pairing` from DS097 (`5b38e52b8`), unchanged and without rebuilding it.
5. Assemble fiber involutions through `Equiv.sigmaFiberEquiv` and `Equiv.sigmaCongrRight`; transport involutivity, fixed-point-freeness, labels and signs.

This is ordinary coefficientwise free-abelian/group-ring pairing used in Freedman section 10. No page-specific theorem attribution is invented.

## Actual validation

- Frozen Target: `build/GroupRingSignPairingTarget-001.json` (DeepSeek's unchanged successful target; two unused-binder warnings).
- Final Main: `build/GroupRingSignPairing-002.json` (zero warnings).
- Exact raw and expanded consumers and actual `#print axioms`: `build/GroupRingSignPairingConsumers-001.json` (zero warnings).
- All-owned audit (1 Target + 3 Main + 2 consumer declarations): `build/AuditGroupRingSignPairing-001.json` (zero warnings).
- Source/hash/object consistency is checked by the executed `finalize.py` and recorded in `FINAL_VERIFICATION.json`.

## Honest remaining gap

This is an algebraic label-preserving pairing. Codex3's `cleanSphereSheetArcsTarget_holds` (`ec7debb99`) can consume distinct same-sheet pairs; actual geometric intersection sign/whisker/group-ring comparison and null-homotopy of that exact Whitney circle still need proof. Immersed/framed/locally flat embedded Whitney disks, Whitney moves, DET, handle cancellation and the complete Freedman theorem are not proved by this packet. No independent human or peer semantic acceptance was performed in this repair task.

No Git commit, push, other-scope write, new model, account, permission or provider change was performed. Root owns host commit and integration.
'''
(p/'REPORT.md').write_text(report)
now=datetime.now(timezone.utc).isoformat()
verification={'task':'DS-204-GROUP-RING-SIGN-PAIRING','status':'EXACT_RAW_TARGET_AUTHOR_COMPILED_STD3_SAFETY_PASS','verified_at':now,'full_task_target_proved':True,'original_freedman_theorem_complete':False,'human_expert_review':'NOT_REVIEWED','independent_semantic_review':'NOT_PERFORMED','attribution':{'mathematical_design_and_original_draft':'DeepSeek','compiler_repair_verified_export_and_gate':'Codex'},'theorem':'Poincare4D.GroupRingSignPairing.exists_label_preserving_opposite_pairing','frozen_target_unchanged':True,'finite_G_assumption':False,'empty_I_allowed':True,'all_owned_logical_declarations':6,'axiom_allowlist':['propext','Classical.choice','Quot.sound'],'all_owned_safety':'PASS','successful_current_compiles':receipts,'commit_sha':None,'commit_owner':'root','reused_dependency_commit':'5b38e52b8','next_real_gap':'geometric intersection sign/whisker/group-ring comparison, then exact Whitney-circle null-homotopy'}
(p/'FINAL_VERIFICATION.json').write_text(json.dumps(verification,indent=2)+'\n')
files=sorted(x for x in p.rglob('*') if x.is_file() and 'objects' not in x.relative_to(p).parts and '__pycache__' not in x.relative_to(p).parts and x.name!='READY_FOR_COMMIT.json')
root=p.parents[2]
manifest={**verification,'files':[str(x.relative_to(root)) for x in files]+[str((p/'READY_FOR_COMMIT.json').relative_to(root))],'file_sha256':{str(x.relative_to(root)):sha(x) for x in files},'note':'No Git executed by repair author. Root host-commits exact listed scope, preserving original DeepSeek draft and mixed attribution.'}
(p/'READY_FOR_COMMIT.json').write_text(json.dumps(manifest,indent=2)+'\n')
print('PACKAGED',len(files)+1,'files; all four current sources, receipts and objects stable')
