from pathlib import Path
from collections import Counter
import json,hashlib,re,subprocess,os,time
W=Path(__file__).resolve().parent;E=W/'fresh_gate_02';sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest();read=lambda p:json.loads(Path(p).read_text())
order=read(W/'recompile-topological-order.json');rows=read(W/'affected-source-bindings.json');raw=read(E/'verification.json');warnings=[]
for run in read(E/'runs.json'):
 p=Path(run['log']);txt=p.read_text();lines=txt.splitlines()
 for line in lines:
  match=re.match(r'^(.*\.lean):(\d+):(\d+): warning(?:\([^)]*\))?: (.*)$',line)
  if not match:continue
  msg=match[4];typ=('unusedVariables'if msg.startswith('Variable name ')and'not explicitly referenced'in msg else'unusedSectionVars'if msg.startswith('automatically included section variable')else'unusedSimpArgs'if msg.startswith('This simp argument is unused')else'deprecatedName'if'has been deprecated'in msg else'UNCLASSIFIED_REQUIRES_ROOT_REVIEW')
  warnings.append({'module':run['module'],'line':int(match[2]),'column':int(match[3]),'kind':typ,'message':msg,'raw_line':line,'raw_log':str(p),'raw_log_sha256':sha(p)})
assert len(warnings)==11;assert Counter(x['kind']for x in warnings)=={'unusedVariables':4,'unusedSectionVars':3,'unusedSimpArgs':3,'deprecatedName':1}
(E/'warning-census.json').write_text(json.dumps({'actual_warning_count':len(warnings),'by_kind':dict(Counter(x['kind']for x in warnings)),'by_module':dict(Counter(x['module']for x in warnings)),'raw_diagnostic_bytes':4802,'raw_compile_harness_count':raw['source_warning_count'],'harness_overcount_explanation':'Unanchored warning regex also counted four Hint lines ending in warning:. No compiler rerun or source change; raw runs/verification preserved.','warnings':warnings},indent=2)+'\n')
(E/'fresh-target-header-input.tsv').write_text(''.join(m+'\t'+str(W/rows[m]['source_snapshot'])+'\t'+str(E/'objects'/Path(*m.split('.')).with_suffix('.olean'))+'\n'for m in order))
T=read(E/'environment.json')['tool'];cmd=[T,'--run',str(W/'HeaderScan.lean'),str(E/'fresh-target-header-input.tsv')];env={k:v for k,v in os.environ.items()if k in {'PATH','HOME','USER','LOGNAME','TMPDIR','LANG','LC_ALL','TZ'}};start=time.monotonic()
with (E/'fresh-target-header.log').open('wb')as f:r=subprocess.run(cmd,cwd=W,env=env,stdout=f,stderr=subprocess.STDOUT,timeout=60)
assert r.returncode==0
headers={};sources={}
for ln in (E/'fresh-target-header.log').read_text().splitlines():
 p=ln.split('\t')
 if p[0]in{'NATIVE','SOURCE'}:(headers if p[0]=='NATIVE'else sources).setdefault(p[1],[]).append({'module':p[2],'isMeta':p[3]=='true','isExported':p[4]=='true','importAll':p[5]=='true'})
assert set(headers)==set(order);assert all(headers[m]==sources[m]==rows[m]['direct_imports']for m in order)
(E/'fresh-target-header-verification.json').write_text(json.dumps({'command':cmd,'exit_code':r.returncode,'seconds':time.monotonic()-start,'native_and_source_and_original_headers_exact':True,'count':12,'fresh_header_log_sha256':sha(E/'fresh-target-header.log')},indent=2)+'\n')
text=(E/'logs/native-all-twelve.log').read_text();idx=max(i for i,x in enumerate(text.splitlines())if x.startswith('DECL\t'));(E/'original-three-theorems.txt').write_text('\n'.join(text.splitlines()[idx+1:])+'\n')
controls=read(E/'hashes-before.json');assert all(sha(p)==h for p,h in controls.items())
for row in read(E/'fresh-source-object-pairs.json').values():
 assert sha(row['source'])==row['source_sha256'];assert all(sha(p)==h for p,h in row['family'].items())
(E/'post-finalize-hashcheck.json').write_text(json.dumps({'all_inputs_match':True,'controlled_inputs':len(controls),'all_twelve_fresh_families_match':True,'fresh_sources_match_original_snapshots':True,'analysis_phase_freeze_sha256':sha(W/'ANALYSIS_FREEZE.json')},indent=2)+'\n')
combined=dict(raw);combined.update({'raw_gate_verification_sha256':sha(E/'verification.json'),'actual_source_warning_count':len(warnings),'actual_source_warning_kinds':dict(Counter(x['kind']for x in warnings)),'source_warning_count':len(warnings),'source_warning_types':dict(Counter(x['kind']for x in warnings)),'raw_counting_bug_preserved_and_corrected_by_separate_census':True,'fresh_native_headers_all12_match_original':True,'analysis_freeze_sha256':sha(W/'ANALYSIS_FREEZE.json'),'original_centered_source_sha256':'dacc4bfddfbd46efcbf603cde6be3af01b4aae21ff429210e6c51b0bfe15231c','old_strict_reference_fail_reclassified':False,'root_acceptance_claimed':False});(W/'verification.json').write_text(json.dumps(combined,indent=2)+'\n')
print('combined verification',sha(W/'verification.json'),'warnings',len(warnings),'owned',raw['all_owned_instances']);print((E/'original-three-theorems.txt').read_text()[:5200])
