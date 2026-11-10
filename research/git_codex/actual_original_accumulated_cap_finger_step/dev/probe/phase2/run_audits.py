from pathlib import Path
import subprocess,sys
r=Path(__file__).resolve().parents[3]
for mod in ['CapFingerAuditOwned','CapFingerAuditContracts','CapFingerAuditConsumption','CapFingerAudit']:
 print('AUDIT_PROBE_START',mod,flush=True)
 p=subprocess.run([sys.executable,str(r/'dev/probe/probe.py'),mod],cwd=r)
 if p.returncode:raise SystemExit(p.returncode)
 dst=r/'source'/(mod+'.lean')
 with dst.open('xb') as f:f.write((r/'dev/probe'/(mod+'.lean')).read_bytes())
 print('AUDIT_OFFICIAL_START',mod,flush=True)
 p=subprocess.run([sys.executable,str(r/'environment/build.py'),mod],cwd=r)
 if p.returncode:raise SystemExit(p.returncode)
 p=subprocess.run([sys.executable,str(r/'dev/probe/phase2/record_module.py'),mod],cwd=r)
 if p.returncode:raise SystemExit(p.returncode)
 print('AUDIT_MODULE_COMPLETE',mod,flush=True)
print('ALL_AUDITS_COMPLETE',flush=True)
