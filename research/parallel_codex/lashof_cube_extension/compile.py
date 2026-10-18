import json,os,subprocess,sys
from pathlib import Path
p=Path(__file__).resolve().parent
e=json.loads((p/(sys.argv[2] if len(sys.argv)>2 else "development-environment.json")).read_text())
s=p/(sys.argv[1]+".lean")
o=p/"development-objects"/(sys.argv[1]+".olean")
r=subprocess.run([e["tool"],"-DautoImplicit=false","--root="+str(p),str(s),"-o",str(o)],cwd=e["cwd"],env={**os.environ,"LEAN_PATH":e["LEAN_PATH"]},stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
(p/(sys.argv[1]+".development.log")).write_text(r.stdout)
print(r.stdout,end="")
sys.exit(r.returncode)
