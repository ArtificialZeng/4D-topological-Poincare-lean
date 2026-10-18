"""Independent fresh source/all-public review, cached direct dependencies."""
from pathlib import Path
import datetime, hashlib, json, os, re, subprocess

WORK = Path(__file__).resolve().parent
ROOT = WORK.parents[1]
SOURCE = WORK / "HalfDiskInteriorPositionTransport.lean"
EV = WORK / "interior-transport-evidence"
OBJ = EV / "objects"
OBJ.mkdir(parents=True, exist_ok=True)
for p in OBJ.glob("HalfDiskInteriorPositionTransport.*"):
    p.unlink()
BASE = WORK / "interior-transport-environment.json"
base = json.loads(BASE.read_text())["LEAN_PATH"]
paths = [p for p in base.split(os.pathsep) if p != str(WORK)]
env = os.environ.copy()
env["LEAN_PATH"] = os.pathsep.join([str(OBJ)] + paths)
lean = ROOT / "toolchains/lean-4.35.0-darwin_aarch64/bin/lean"
query = "Poincare4D.WhitneyFillingPosition.HalfDiskInteriorPositionTransport.parameterized_interior_position"
audit = EV / "AxiomAudit.lean"
audit.write_text("import HalfDiskInteriorPositionTransport\n#print axioms " + query + "\n")
cfg = EV / "environment.json"
cfg.write_text(json.dumps({"LEAN_PATH":env["LEAN_PATH"],"author_objects_excluded":True},indent=2)+"\n")
tracked = [SOURCE, BASE, Path(__file__).resolve(), audit, cfg,
    ROOT / "research/whitney_boundary_consumer/HalfDiskClearingInputs.lean",
    ROOT / "research/whitney_boundary_consumer/parameter-bundle-evidence/objects/HalfDiskClearingInputs.olean",
    ROOT / "research/whitney_boundary_consumer/HalfDiskParameterGeometry.lean",
    ROOT / "research/whitney_boundary_consumer/parameter-bundle-evidence/objects/HalfDiskParameterGeometry.olean",
    ROOT / "research/whitney_boundary_consumer/HalfDiskParameterDerivative.lean",
    ROOT / "research/whitney_boundary_consumer/parameter-bundle-evidence/objects/HalfDiskParameterDerivative.olean",
    ROOT / "research/core_reembedding/WhitneyGeneralPosition.lean",
    ROOT / "research/core_reembedding/WhitneyGeneralPosition.olean"]
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
hashes = lambda: {str(p.relative_to(ROOT)):sha(p) for p in tracked}
before=hashes()
(EV/"hashes-before.json").write_text(json.dumps(before,indent=2)+"\n")
public=re.findall(r"^\s*(?:theorem|def|lemma|abbrev|instance)\s+([^\s({:]+)",SOURCE.read_text(),re.M)
assert public==[query.rsplit('.',1)[1]]
forbidden=re.findall(r"\b(?:sorry|admit|axiom|sorryAx|unsafe)\b",SOURCE.read_text())
assert not forbidden
runs=[]
for stage,path in [("whole-source",SOURCE),("all-public-axioms",audit)]:
    cmd=[str(lean),"--root="+str(path.parent),str(path)]
    if path==SOURCE: cmd += ["-o",str(OBJ/"HalfDiskInteriorPositionTransport.olean")]
    q=subprocess.run(cmd,cwd=ROOT/"stable435/formal",env=env,capture_output=True,text=True)
    out=q.stdout+q.stderr
    (EV/(stage+".log")).write_text(out)
    runs.append({"stage":stage,"command":cmd,"exit_code":q.returncode,"diagnostic_bytes":len(out.encode()),"warnings":out.count("warning:")})
    print(stage,q.returncode,len(out.encode()),flush=True)
    if q.returncode: print(out,flush=True);break
after=hashes()
(EV/"hashes-after.json").write_text(json.dumps(after,indent=2)+"\n")
log=(EV/"all-public-axioms.log").read_text() if (EV/"all-public-axioms.log").exists() else ''
reported=re.findall(r"^'([^']+)' (?:depends on axioms:|does not depend on any axioms)",log,re.M)
axioms=sorted({a.strip() for g in re.findall(r"depends on axioms:\s*\[([^\]]*)\]",log) for a in g.split(',') if a.strip()})
passed=(len(runs)==2 and all(r['exit_code']==r['warnings']==0 for r in runs) and runs[0]['diagnostic_bytes']==0 and reported==[query] and set(axioms)<={'propext','Classical.choice','Quot.sound'} and before==after)
record={"pass":passed,"source_count":1,"sources":{str(SOURCE.relative_to(ROOT)):sha(SOURCE)},"public_count":1,"all_public_queries":[query],"axioms":axioms,"runs":runs,"hashes_unchanged":before==after,"tracked_hash_count":len(before),"forbidden_tokens":forbidden,"author_objects_excluded":True,"official_toolchain":subprocess.check_output([str(lean),'--version'],text=True).strip(),"scope":"Author fresh own source/all1. Cached verified parameter and historical inputs reused and explicitly hashed; no claim of full import-closure rebuild or independent peer review.","recorded_utc":datetime.datetime.now(datetime.timezone.utc).isoformat()}
(EV/"verification.json").write_text(json.dumps(record,indent=2)+"\n")
print(json.dumps({k:record[k] for k in ['pass','sources','axioms','tracked_hash_count','hashes_unchanged']},indent=2),flush=True)
raise SystemExit(0 if passed else 1)
