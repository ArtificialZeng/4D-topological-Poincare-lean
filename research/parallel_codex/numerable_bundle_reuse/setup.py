from pathlib import Path
import json,hashlib,shutil
W=Path(__file__).resolve().parent;ROOT=W.parents[2]
UP=ROOT/'research/mathlib_open_pr_audit/external_classifying_bundles'
scope=json.loads((UP/'NUMERABLE_IMPORT_SCOPE.json').read_text());meta=json.loads((UP/'REPOSITORY_FREEZE.json').read_text())
assert meta['commit']=='233dd24b6b8e69c0dd083cab1744cba3f7f34810'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
assert sha(UP/'repository-source.tar.gz')==meta['archive_sha256']
hs={x['path']:x['sha256'] for x in meta['sources']};prov={}
for n,d in scope['modules'].items():
 p=ROOT/d['path'];r=p.relative_to(UP/'repository');assert sha(p)==hs[str(r)]
 q=W/'ported'/r;q.parent.mkdir(parents=True,exist_ok=True)
 if not q.exists():shutil.copyfile(p,q)
 prov[n]=dict(upstream_source=str(p.relative_to(ROOT)),upstream_sha256=sha(p),ported_source=str(q.relative_to(ROOT)))
(W/'UPSTREAM_PROVENANCE.json').write_text(json.dumps(dict(repository='https://github.com/peabrainiac/classifying-bundles',commit=meta['commit'],archive_sha256=meta['archive_sha256'],module_count=len(prov),modules=prov),indent=2)+'\n')
# The fixed archive has no LICENSE file. Retain every upstream Apache 2.0
# source header, and supply the standard license text from the pinned Mathlib copy.
shutil.copyfile(ROOT/'stable435/formal/.lake/packages/mathlib/LICENSE',W/'LICENSE')
(W/'UPSTREAM_LICENSE_NOTE.md').write_text('''# Upstream attribution and license\n\nThe exact fixed snapshot is peabrainiac/classifying-bundles commit 233dd24b6b8e69c0dd083cab1744cba3f7f34810. All fourteen full source headers retain their original 2026 Ben Eltschig copyright, author attribution and explicit Apache 2.0 notice. No LICENSE file is present in the fixed upstream tar; `LICENSE` supplies the standard Apache 2.0 text copied from the pinned Mathlib repository, without asserting that a missing upstream file existed. `UPSTREAM_PROVENANCE.json` records every exact upstream file hash and its complete port copy. Subsequent compatibility changes are recorded as full diffs; original sources and snapshots remain read-only.\n''')
