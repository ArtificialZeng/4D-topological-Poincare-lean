import json, hashlib, os, subprocess, datetime
ROOT='/Users/zeng/Lean4D-worktrees/deepseek-5/research/git_deepseek/DS-020-point-end-countability'
BANK='/Users/zeng/Lean4D-worktrees/codex/research/git_codex/radial_family_joint_bank/fresh_gate_02'
BANKROOT='/Users/zeng/Lean4D-worktrees/codex/research/git_codex/radial_family_joint_bank'
LEAN='/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/toolchains/lean-4.35.0-darwin_aarch64/bin/lean'
DISP='/Users/zeng/Lean4D-worktrees/codex/research/git_codex/radial_joint_reference_root_disposition/ROOT_DISPOSITION.json'
DIAG=os.path.join(BANKROOT,'diagnostic_01/verification.json')
PAIRS=os.path.join(BANKROOT,'selected-source-object-pairs.json')

def sha(p):
    h=hashlib.sha256()
    with open(p,'rb') as f:
        for b in iter(lambda:f.read(1<<20),b''): h.update(b)
    return h.hexdigest()

def info(p):
    if not os.path.exists(p): return None
    return {'path':p,'sha256':sha(p),'bytes':os.path.getsize(p),'symlink':os.path.islink(p)}

pairs=json.load(open(PAIRS))
FRESH=os.path.join(BANK,'fresh-source-object-pairs-before-audit.json')
fresh=json.load(open(FRESH))
owned_imports=['PunctureRaySeedPrimitive','Mathlib.Topology.Compactness.SigmaCompact',
 'Mathlib.Data.Set.Countable','Mathlib.Topology.Compactness.LocallyFinite',
 'Mathlib.Topology.Maps.Basic','Mathlib.Topology.MetricSpace.ProperSpace',
 'Mathlib.Analysis.Normed.Module.FiniteDimension',
 'Mathlib.Analysis.InnerProductSpace.PiL2','Mathlib.Tactic','Init']
bindings=[]
for m in owned_imports:
    origin='selected-source-object-pairs'
    e=pairs.get(m)
    if m in fresh:
        origin='fresh_gate_02-fresh-source-object-pairs'
        e=fresh[m]
    if e is None:
        bindings.append({'module':m,'manifest_entry':None}); continue
    rel=None
    if '/old_objects/' in e['selected_object']:
        rel=e['selected_object'].split('/old_objects/',1)[1]
    elif '/fresh_gate_02/objects/' in e['selected_object']:
        rel=e['selected_object'].split('/fresh_gate_02/objects/',1)[1]
    bank_obj=os.path.join(BANK,'objects',rel) if rel else None
    fam=[]
    if rel:
        if isinstance(e.get('family'),dict):
            for fp,fs in e['family'].items():
                frel=fp.split('/fresh_gate_02/objects/',1)[1] if '/fresh_gate_02/objects/' in fp else None
                bp=os.path.join(BANK,'objects',frel) if frel else None
                fam.append({'relative':frel,'bank_path':bp,'manifest_sha256':fs,
                            'actual_sha256':sha(bp) if bp and os.path.exists(bp) else None})
        else:
            for f in e.get('family',[]):
                frel=f['selected'].split('/old_objects/',1)[1] if '/old_objects/' in f['selected'] else None
                bp=os.path.join(BANK,'objects',frel) if frel else None
                fam.append({'relative':frel,'bank_path':bp,'manifest_sha256':f['sha256'],
                            'actual_sha256':sha(bp) if bp and os.path.exists(bp) else None})
    bindings.append({'module':m,'pair_origin':origin,
        'source':e['source'],'source_sha256':e['source_sha256'],
        'source_actual_sha256':sha(e['source']) if os.path.exists(e['source']) else None,
        'manifest_object_sha256':e['object_sha256'],
        'bank_object':bank_obj,'bank_object_actual_sha256':sha(bank_obj) if bank_obj and os.path.exists(bank_obj) else None,
        'object_sha_matches_manifest': bool(bank_obj and os.path.exists(bank_obj) and sha(bank_obj)==e['object_sha256']),
        'native_family':fam,
        'native_family_all_match': all(x['actual_sha256']==x['manifest_sha256'] for x in fam) if fam else None})

# selected files before/after
ours_src=['sources/OriginalPointEndData.lean','sources/EndCenterControl.lean','sources/Audit.lean']
before={
 'sources/OriginalPointEndData.lean':None,
 'sources/EndCenterControl.lean':sha('/Users/zeng/Lean4D-worktrees/codex/research/git_codex/ds013_end_center_control_peer/sources/EndCenterControl.lean'),
 'sources/Audit.lean':None,
 'objects/EndCenterControl.olean':None,
 'objects/OriginalPointEndData.olean':None,
}
sel=[]
for rel in ours_src:
    sel.append({'role':'owned-source','path':os.path.join(ROOT,rel),'before':before[rel],'after':sha(os.path.join(ROOT,rel))})
for rel in ['objects/EndCenterControl.olean','objects/OriginalPointEndData.olean']:
    sel.append({'role':'owned-main-object','path':os.path.join(ROOT,rel),'before':bool(os.path.exists(os.path.join(ROOT,rel))),'before_present_during_this_task':True,'after':sha(os.path.join(ROOT,rel))})
for b in bindings:
    if b.get('bank_object'):
        sel.append({'role':'inherited-bank-main-object','module':b['module'],'path':b['bank_object'],
                    'before_manifest_or_expected':b['manifest_object_sha256'],'after':b['bank_object_actual_sha256']})

ev={
 'task':'DS-020-POINT-END-AND-COUNTABILITY',
 'generated_at_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
 'bank':{'root':BANK,'lean_path':os.path.join(BANK,'objects'),
   'environment':info(os.path.join(BANK,'environment.json')),
   'final_freeze':info(os.path.join(BANK,'FINAL_FREEZE.json')),
   'selected_source_object_pairs':info(PAIRS),
   'fresh_source_object_pairs_before_audit':info(FRESH)},
 'tool':{'path':LEAN,'sha256':sha(LEAN)},
 'root_disposition':{'path':DISP,'sha256':sha(DISP),'commit':'61aa16b224ac31b5cd1964fc1be2d88a097cd232',
   'raw_strict_result':json.load(open(DISP))['raw_strict_result'],
   'original_strict_fail_preserved':json.load(open(DISP))['exact_recommendation']['original_strict_fail_preserved']},
 'strict_fail_diagnostic':{'path':DIAG,'sha256':sha(DIAG),'status':json.load(open(DIAG))['status']},
 'direct_import_bindings':bindings,
 'selected_files_before_after':sel,
}
json.dump(ev,open(os.path.join(ROOT,'evidence/joint-bank-binding.json'),'w'),indent=2)
print('wrote joint-bank-binding.json; imports',len(bindings),'all_obj_match',all(b.get('object_sha_matches_manifest',True) for b in bindings),
      'all_family_match',all(b.get('native_family_all_match',True) for b in bindings))
