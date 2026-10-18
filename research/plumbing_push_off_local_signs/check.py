from pathlib import Path
import os,subprocess
r=Path(__file__).resolve().parents[2];w=Path(__file__).resolve().parent
p=subprocess.run([str(r/'toolchains/lean-4.35.0-darwin_aarch64/bin/lake'),'env','lean','--root='+str(w),'-o',str(w/'PlumbingPushOffLocalSigns.olean'),str(w/'PlumbingPushOffLocalSigns.lean')],cwd=r/'stable435/formal',capture_output=True,text=True)
s=p.stdout+p.stderr;(w/'initial-check.log').write_text(s);print(p.returncode,s,flush=True)
raise SystemExit(p.returncode)
