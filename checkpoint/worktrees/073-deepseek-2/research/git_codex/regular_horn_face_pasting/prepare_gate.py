from pathlib import Path
import hashlib,json,os,subprocess
W=Path(__file__).resolve().parent
D=W/'preparation';D.mkdir(exist_ok=False)
read=lambda p:json.loads(Path(p).read_text())
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
cfg=read(W/'development/environment.json')
paths=[p for p in cfg['LEAN_PATH'].split(':') if not Path(p).is_relative_to(W)]
cfg.update(cwd=str(W),LEAN_PATH=':'.join(paths),scope='AUTHOR target preflight, no own or author target object fallbacks')
(D/'environment.json').write_text(json.dumps(cfg,indent=2)+'\n')
env={k:v for k,v in os.environ.items() if k in {'PATH','HOME','USER','LOGNAME','TMPDIR','TMP','TEMP','LANG','LC_ALL','LC_CTYPE','TZ'}}
env['LEAN_PATH']=cfg['LEAN_PATH']
reader=D/'PriorLoader.input';reader.write_text('''import CubeSimplex
import PoincareLib.Topology.Homotopy.Simplex.Singular.SimplexHornFilling
import FiniteParameterFamilyPasting
import Lean
open Lean Elab Command in
run_cmd do
 for m in (← getEnv).header.moduleNames do
  liftIO <| IO.println s!"LOAD\\t{m}\\t{← findOLean m}"
''')
r=subprocess.run([cfg['tool'],'--stdin'],cwd=W,env=env,input=reader.read_text(),text=True,capture_output=True,timeout=300)
log=r.stdout+r.stderr;(D/'prior-loader.log').write_text(log);assert r.returncode==0 and 'error:' not in log,log
actual=dict(l.split('\t')[1:] for l in log.splitlines() if l.startswith('LOAD\t'))
bankpath=W.parent/'horn_handle_transport_peer/evidence/inherited-source-object-pairs.json';bank=read(bankpath)
legacy=Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182')
rows={};new=[]
for m,selected in actual.items():
 physical=Path(selected).resolve(strict=True);oh=sha(physical)
 if m in bank:
  old=bank[m];assert old['physical_object']==str(physical) and old['object_sha256']==oh,(m,selected)
  src=Path(old['source']);assert sha(src)==old['source_sha256'],m
  provenance={'status':'EXACT_FROZEN_PRIOR_SOURCE_MAIN_MATCH','record':str(bankpath),'record_sha256':sha(bankpath),'inherited_role':old.get('source_role')}
 else:
  rel=Path(*m.split('.')).with_suffix('.lean')
  possible=[legacy/'stable435/formal'/rel,legacy/'stable435/differential-geometry'/rel]
  src=next((p for p in possible if p.exists()),None)
  assert src is not None,(m,selected,'no source')
  assert str(physical).startswith(str(legacy/'stable435/formal/.lake/build/lib/lean')),(m,physical)
  provenance={'status':'EXISTING_REFERENCE_BUILD_SOURCE_MAIN_SNAPSHOT_NOT_PRIOR_PEER_BANK','prior_bank_did_not_load_this_module':True,'freshly_recompiled':False,'source_API_read_this_task':m.endswith('SimplexHornFilling')}
  new.append(m)
 rows[m]={'source':str(src),'source_sha256':sha(src),'selected_object':selected,'physical_object':str(physical),'object_sha256':oh,'provenance':provenance}
(D/'inherited-source-object-pairs.json').write_text(json.dumps(rows,indent=2)+'\n')
(D/'new-reference-boundary.json').write_text(json.dumps(new,indent=2)+'\n')
print(json.dumps({'actual_prior_modules':len(actual),'exact_prior_bank':len(actual)-len(new),'additional_reference_build_modules':new},indent=2),flush=True)
