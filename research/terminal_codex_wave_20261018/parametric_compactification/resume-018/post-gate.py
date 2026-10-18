"""Finish reporting after a host parser failure, without any Lean rerun.

The fresh16 compiles and independent strict native audit exited0. The original
verify.py incorrectly parsed Lean's #[...] axiom Array as a List. Preserve that
runner/log unchanged; parse the original native output with its actual syntax.
"""
from pathlib import Path
from datetime import datetime,timezone
import hashlib,json,re,subprocess
R=Path(__file__).resolve().parent;ROOT=R.parents[3];WAVE=R.parent.parent
A=WAVE/'proper_joint_handles/resume-010';EV=R/'evidence';OBJ=R/'objects'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
read=lambda p:json.loads(Path(p).read_text())
rel=lambda p:str(Path(p).relative_to(ROOT))
save=lambda p,d:p.write_text(json.dumps(d,indent=2,ensure_ascii=False)+'\n')
self_hash=sha(Path(__file__));sf=read(R/'SOURCE_FREEZE.json');math=sf['mathematical_source_order'];aux=sf['auditors'];own=math+aux
before=read(EV/'hashes-before.json');runs=read(EV/'runs.json')
assert len(runs)==18 and all(d['exit_code']==0 and d['warning_count']==0 for d in runs)
assert [d['stage'] for d in runs]==['prior-loader',*own,'independent-all-owned']
for n in math:assert (EV/(n+'.log')).read_bytes()==b''
fresh=read(EV/'fresh-artifacts-immediate.json');assert all(sha(ROOT/n)==h for n,h in fresh.items())
audit=EV/'independent-all-owned.input';logpath=EV/'independent-all-owned.log';log=logpath.read_text()
assert runs[-1]['source_or_reader_sha256']==sha(audit) and len(log.encode())==runs[-1]['output_bytes']
assert 'warning:' not in log and 'error:' not in log
rows=[];counts={};loaded={}
for line in log.splitlines():
    if line.startswith('LOAD\t'):
        _,n,p=line.split('\t');assert n not in loaded
        loaded[n]=dict(selected_path=p,physical_object=str(Path(p).resolve()),sha256=sha(p))
    elif line.startswith('DECL\t'):
        _,m,n,internal,private,raw=line.split('\t')
        match=re.fullmatch(r'#\[(.*)\]',raw);assert match,('Unexpected axiom Array syntax',raw)
        axs=[s.strip() for s in match[1].split(',') if s.strip()]
        assert set(axs)<={'propext','Classical.choice','Quot.sound'}
        rows.append(dict(module=m,name=n,internal=internal=='true',private=private=='true',axioms=axs))
    elif line.startswith('OWNER\t'):
        _,n,c=line.split('\t');assert n not in counts;counts[n]=int(c)
assert set(counts)==set(own) and len(rows)==len({d['name'] for d in rows})==sum(counts.values())
assert all(counts[n]==sum(d['module']==n for d in rows) for n in own)
assert all(counts[n]>0 for n in math) and all(counts[n]==0 for n in aux)
headers=read(EV/'real-headers.json');assert set(headers)==set(loaded)
prior=read(EV/'prior-loader.json');assert set(prior)==set(loaded)-set(own)
for n,d in prior.items():assert loaded[n]==d
for n in own:
    p=OBJ/(n+'.olean');assert loaded[n]['selected_path']==str(p) and not p.is_symlink()
    stage=next(d for d in runs if d['stage']==n);assert sha(p)==stage['object_sha256']
save(EV/'compiled-declarations.json',rows);save(EV/'owner-counts.json',counts);save(EV/'actual-loader.json',loaded)
save(EV/'actual-loader-provenance.json',{n:dict(**d,source=headers[n]['source'],source_sha256=sha(ROOT/headers[n]['source'])) for n,d in loaded.items()})
av=read(A/'verification.json')
save(EV/'author-census-comparison.json',dict(independent_math_count=sum(counts[n] for n in math),author_math_count=av['own_math_declaration_count'],
    module_counts_match_author={n:counts[n]==av['compiled_counts'][n] for n in math},native_measured_auditor_counts={n:counts[n] for n in aux},counts_were_measured_not_forced=True))
(R/'ALL_OWNED_DECLARATIONS.tsv').write_text('module\tname\tinternal\tprivate\taxioms\n'+''.join('\t'.join([d['module'],d['name'],str(d['internal']),str(d['private']),','.join(d['axioms'])])+'\n' for d in rows))
print('Checking original before/after locks',len(before),flush=True)
after={n:sha(ROOT/n) for n in before};save(EV/'hashes-after.json',after);assert before==after
author_before=read(EV/'author-before.json');save(EV/'author-after.json',{n:sha(ROOT/n) for n in author_before})
assert read(EV/'author-after.json')==author_before
cfg=read(EV/'environment.json');version=subprocess.check_output([cfg['tool'],'--version'],text=True).strip()
assert version=='Lean (version 4.35.0, arm64-apple-darwin24.6.0, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)'
assert sha(Path(__file__))==self_hash
save(EV/'post-gate-recovery.json',dict(status='PASS_WITH_PRESERVED_HOST_REPORTING_FAILURE',failure='verify.py parsed native axiom Array #[...] using a List parser; all16 compiles and strict native audit had already exited0.',
    original_runner=rel(R/'verify.py'),original_runner_sha256=sha(R/'verify.py'),failed_runner_log=rel(R/'fresh-gate.log'),failed_runner_log_sha256=sha(R/'fresh-gate.log'),
    recovery_script=rel(Path(__file__)),recovery_script_sha256=self_hash,recovery_script_unchanged=True,
    native_audit_output=rel(logpath),native_audit_output_sha256=sha(logpath),native_proof_or_audit_rerun=False,new_compilation=False,
    only_reporting_parser_changed=True,original_hash_locks_unchanged=True,recorded_utc=datetime.now(timezone.utc).isoformat()))
save(EV/'native-verification.json',dict(status='INDEPENDENT_NATIVE_PASS_SEMANTIC_FINALIZATION_PENDING',model='gpt-6.1-sol',model_reasoning_effort='max',
    toolchain=version,fresh_whole_sources=len(own),fresh_mathematical_sources=len(math),fresh_auditor_sources=len(aux),
    all_owned_math=sum(counts[n] for n in math),all_owned_auditors=sum(counts[n] for n in aux),owner_counts=counts,
    public_count=sum(not d['internal'] and not d['private'] for d in rows),private_count=sum(d['private'] for d in rows),
    internal_includes_private=sum(d['internal'] for d in rows),generated_nonprivate_count=sum(d['internal'] and not d['private'] for d in rows),
    axioms=sorted({a for d in rows for a in d['axioms']}),strict_native_std3_safety=True,all_owned_private_generated_and_auditors=True,native_setExporting_false=True,
    no_own_axioms_unsafe_partial_implemented_by=True,source_no_sorry_admit_or_forbidden_forms=True,
    mathematical_whole_sources_zero_diagnostics=True,auditors_zero_diagnostics_informational_output_preserved=True,
    actual_loader_count=len(loaded),accepted_prerequisite_pairs=len(prior),real_headers_equal_loader_set=True,
    no_author_or_development_target_fallback=True,source_object_family_locks_unchanged=True,hash_lock_count=len(before),
    author_frozen_artifacts_unchanged=True,accepted_peer_frozen_artifacts_unchanged=True,old_libraries_rebuilt=False,old_declarations_reaudited=False,
    reviewer_authored_targets=[],independent_mathematical_review=True,root_acceptance_claimed=False,canonical_integration_performed=False,
    finite_lower_handle_adjunction_proved=False,full_finite_handle_attachment_proved=False,original_poincare_complete=False,
    host_reporting_parser_failure_preserved=True,recovery_reused_original_successful_native_output=True,native_rebuild_or_audit_rerun_for_reporting=False,
    write_scope='resume-018 only',recorded_utc=datetime.now(timezone.utc).isoformat()))
p=read(R/'progress.json');p.update(status='in_progress',milestone='fresh16_native_std3_PASS_array_parser_reporting_recovered_handoff_pending',
    all_owned_math=sum(counts[n] for n in math),auditor_owners={n:counts[n] for n in aux},actual_loader_count=len(loaded),hash_locks=len(before),
    host_reporting_failure_preserved=True,no_native_rebuild_or_rerun=True,updated_utc=datetime.now(timezone.utc).isoformat());save(R/'progress.json',p)
print('INDEPENDENT NATIVE PASS',sum(counts.values()),counts,len(loaded),flush=True)
