from pathlib import Path
import os,subprocess,sys
s=Path(__file__).resolve().parent;r=s.parents[1]
e=os.environ.copy();e['PATH']=str(r/'toolchains/lean-4.35.0-darwin_aarch64/bin')+':'+e['PATH'];base=subprocess.check_output(['lake','env','printenv','LEAN_PATH'],cwd=r/'stable435/formal',env=e,text=True).strip();e['LEAN_PATH']=str(s)+':'+base
name=sys.argv[1] if len(sys.argv)>1 else 'CountableChartBallCover';f=s/(name+'.lean');p=subprocess.run([str(r/'toolchains/lean-4.35.0-darwin_aarch64/bin/lean'),'--root='+str(s),str(f),'-o',str(f.with_suffix('.olean'))],cwd=r/'stable435/formal',env=e,text=True,capture_output=True);out=p.stdout+p.stderr;(s/(name+'.log')).write_text(out);print(out,end='');raise SystemExit(p.returncode)
