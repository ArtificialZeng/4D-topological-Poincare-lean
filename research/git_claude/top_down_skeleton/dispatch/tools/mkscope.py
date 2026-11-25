#!/usr/bin/env python3
"""Lead tool: create a worker scope with a working environment (own objects first, then the lead's ideal_step_three
environment), the official build script without an allow-list, and a no-receipt probe runner."""
import json, pathlib, re, sys
scope = pathlib.Path(sys.argv[1]); purpose = sys.argv[2]
extra = sys.argv[3:]          # extra LEAN_PATH directories (read-only suppliers), placed after the scope's objects
base = pathlib.Path('/Users/zeng/Lean4D-worktrees/claude/research/git_claude/ideal_step_three')
for d in ['source', 'objects', 'build', 'environment', 'dev/probe/runs', 'dev/probe/objs']:
    (scope / d).mkdir(parents=True, exist_ok=True)
e = json.loads((base / 'environment/environment.json').read_text())
e['scope'] = str(scope); e['objects'] = str(scope / 'objects'); e['source_dir'] = str(scope / 'source')
e['purpose'] = purpose
e['LEAN_PATH'] = ':'.join([str(scope / 'objects')] + extra + [e['LEAN_PATH']])
(scope / 'environment/environment.json').write_text(json.dumps(e, indent=1) + '\n')
b = (base / 'environment/build.py').read_text()
b = re.sub(r"allowed=\{[^\n]*\}\nif len\(sys.argv\)!=2 or sys.argv\[1\] not in allowed:\n    raise SystemExit\([^\n]*\)\n",
           "import re\nif len(sys.argv)!=2 or not re.fullmatch(r'[A-Za-z][A-Za-z0-9_]*', sys.argv[1]):\n    raise SystemExit('One local module name required')\n", b)
assert 'allowed=' not in b
(scope / 'environment/build.py').write_text(b)
probe = '''#!/usr/bin/env python3
# No-receipt probe (not evidence). Same lean, same LEAN_PATH (probe objects first). Watchdog: max_seconds of the scope's
# environment.json (default 240 s) / 8 GiB.
# usage: python3 dev/probe/run.py dev/probe/X.lean [X.olean]   -- every run is archived under dev/probe/runs/
import json,os,subprocess,sys,time,shutil,pathlib
P=pathlib.Path(__file__).resolve().parent; ROOT=P.parent.parent
e=json.load(open(ROOT/'environment/environment.json'))
src=pathlib.Path(sys.argv[1]).resolve(); out=sys.argv[2] if len(sys.argv)>2 else None
n=len(list((P/'runs').iterdir())); tag='%03d-%s'%(n+1,src.stem)
d=P/'runs'/tag; d.mkdir(); shutil.copy(src,d/(src.name+'.txt'))
cmd=[e['lean'],'-DautoImplicit=false','-DmaxHeartbeats=8000000',str(src)]
if out: cmd+=['-o',str(P/'objs'/out)]
env=dict(os.environ); env['LEAN_PATH']=str(P/'objs')+':'+e['LEAN_PATH']
for k in ['LEAN_SYSROOT','LEAN_SRC_PATH']: env.pop(k,None)
t=time.time(); peak=0; killed=None
with open(d/'log.txt','w') as f:
    p=subprocess.Popen(cmd,cwd=str(P),env=env,stdout=f,stderr=subprocess.STDOUT)
    while p.poll() is None:
        try: rss=int(subprocess.run(['ps','-o','rss=','-p',str(p.pid)],capture_output=True,text=True).stdout.strip() or 0)
        except Exception: rss=0
        peak=max(peak,rss)
        if rss>8*1048576: killed='RSS'; p.terminate(); break
        if time.time()-t>e.get('max_seconds',240): killed='TIME'; p.terminate(); break
        time.sleep(0.5)
    code=p.wait()
with open(d/'log.txt','a') as f: f.write('\\nexit=%s killed=%s peak_rss_kb=%d secs=%.0f run=%s\\n'%(code,killed,peak,time.time()-t,tag))
print(open(d/'log.txt').read()[-6000:])
sys.exit(0 if code==0 and not killed else 1)
'''
(scope / 'dev/probe/run.py').write_text(probe)
print('scope ready:', scope)
