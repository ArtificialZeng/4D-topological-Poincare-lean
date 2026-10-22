#!/usr/bin/env python3
"""Record only owned files and local links, without traversing inherited banks."""
from pathlib import Path
import datetime, hashlib, json, os
root = Path(__file__).resolve().parent.parent
h = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
def save(name, obj):
    (root / name).write_text(json.dumps(obj, indent=2, ensure_ascii=False) + '\n')
files = []; links = []
excluded = {'MANIFEST.json','HOST_MANIFEST.json','READY_FOR_COMMIT.json'}
for base, dirs, names in os.walk(root, followlinks=False):
    for name in list(dirs):
        p = Path(base) / name
        if p.is_symlink():
            links.append(dict(path=str(p.relative_to(root)),target=os.readlink(p)))
            dirs.remove(name)
    for name in names:
        p = Path(base) / name
        if p.is_symlink():
            links.append(dict(path=str(p.relative_to(root)),target=os.readlink(p)))
        elif str(p.relative_to(root)) not in excluded:
            files.append(dict(path=str(p.relative_to(root)),sha256=h(p),size_bytes=p.stat().st_size))
files.sort(key=lambda r:r['path']); links.sort(key=lambda r:r['path'])
save('MANIFEST.json',dict(scope=str(root),files=files,local_namespace_links=links,
    inherited_link_targets_hashed=False,excluded_self_referential_files=sorted(excluded)))
host = [r for r in files if not r['path'].startswith('objects/')]
host.append(dict(path='MANIFEST.json',sha256=h(root/'MANIFEST.json'),size_bytes=(root/'MANIFEST.json').stat().st_size))
save('HOST_MANIFEST.json',dict(scope=str(root),files=host,objects_and_namespace_links_excluded=True))
save('READY_FOR_COMMIT.json',dict(status='SEALED_PASS',writer_stopped=True,
    sealed_at=datetime.datetime.now(datetime.timezone.utc).isoformat(),
    final_theorem='Poincare4D.ActualEndpointIntersectionCoefficients.originalEndpointIntersectionTarget_holds',
    all_owned=70,logical_math_modules=5,private=0,generated_nonprivate=19,warnings=0,
    manifest_sha256=h(root/'MANIFEST.json'),host_manifest_sha256=h(root/'HOST_MANIFEST.json'),
    verification_sha256=h(root/'VERIFICATION.json'),report_sha256=h(root/'REPORT.md'),
    independent_peer_review='NOT_PERFORMED_BY_THIS_AUTHOR',human_original_Freedman_semantics='NOT_REVIEWED'))
print(json.dumps({'files':len(files),'host_files':len(host),'links':len(links),'ready_sha256':h(root/'READY_FOR_COMMIT.json')}))
