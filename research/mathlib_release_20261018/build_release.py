from pathlib import Path
import datetime,hashlib,json,re,shutil,zipfile
ROOT=Path(__file__).resolve().parents[2]
R=Path(__file__).resolve().parent
S=ROOT/'research/mathlib_foundations'
P=R/'geometry-foundations-20261018'
P.mkdir(exist_ok=True)
def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
old=json.loads((S/'verification-435-relative/verification.json').read_text())
progress=json.loads((S/'progress.json').read_text())
modules=['CompactImmersion','FiniteRegularFiber','RelativeSmoothGerm','CompactSelfIntersections',
 'CompactRegularStability','CoincidenceStability','CountableImageAvoidance','CompactTripleAvoidance',
 'SelfCoincidenceStability','ProperSelfIntersections','RelativeSelfSeparation','Applications','GeometryFoundations']
assert old['source_count']==13 and old['query_count']==33 and old['pass']
source_hashes={}
by_module={}
for m in modules:
 p=S/(m+'.lean');assert sha(p)==progress['source_hashes'][str(p.relative_to(ROOT))]
 shutil.copyfile(p,P/p.name);source_hashes[p.name]=sha(p)
 names=re.findall(r'^theorem\s+([\w.]+)',p.read_text(),re.M)
 if m=='Applications':names=['FoundationApplications.'+n for n in names]
 by_module[m]=names
assert [n for m in modules for n in by_module[m]]==old['public_declarations']
for n in ['LICENSE','lakefile.toml','lean-toolchain']:shutil.copyfile(S/n,P/n)
(P/'SOURCE_SHA256.json').write_text(json.dumps(source_hashes,indent=2)+'\n')
(P/'DECLARATIONS.json').write_text(json.dumps({'module_order':modules,'by_module':by_module,'public_declarations':old['public_declarations'],'core_public_count':32,'application_public_count':1,'total':33},indent=2)+'\n')
(P/'DECLARATIONS.md').write_text('# Public declaration inventory\n\n32 general declarations plus one application; the umbrella introduces none.\n\n'+''.join('## '+m+'\n\n'+(''.join('- `'+n+'`\n' for n in by_module[m]) or 'Import umbrella only.\n')+'\n' for m in modules))
pins={'baseline435':{'lean_version':'4.35.0','lean_toolchain':'leanprover/lean4:v4.35.0','mathlib_commit':'56a005855ea17e0b0958f73ec801ae140b0a1679'},'historical436':{'lean_version':'4.36.0-rc1','lean_toolchain':'leanprover/lean4:v4.36.0-rc1','mathlib_commit':'fbc1661a327737928fe9d69b74f7deaa09eecfbc','scope':'Historical tested snapshot, not a claim about current Mathlib master.'}}
(P/'PINS.json').write_text(json.dumps(pins,indent=2)+'\n')
(P/'versions').mkdir(exist_ok=True)
(P/'versions/lakefile.historical436.toml').write_text((P/'lakefile.toml').read_text().replace(pins['baseline435']['mathlib_commit'],pins['historical436']['mathlib_commit']))
(P/'versions/lean-toolchain.historical436').write_text(pins['historical436']['lean_toolchain']+'\n')
H=P/'history';H.mkdir(exist_ok=True);index=[]
for tag in ['435','436']:
 d=S/f'verification-{tag}-relative';v=json.loads((d/'verification.json').read_text());assert v['pass'] and v['query_count']==33
 target=H/('author-'+tag);target.mkdir(exist_ok=True)
 for fn in ['verification.json','axioms.log']:
  assert (d/fn).is_file();shutil.copyfile(d/fn,target/fn)
 index.append({'role':'historical aggregate author validation','original':str((d/'verification.json').relative_to(ROOT)),'original_sha256':sha(d/'verification.json'),'bundle_record':str((target/'verification.json').relative_to(P)),'fresh_source_count':13,'public_query_count':33,'mathlib_commit':v['mathlib_commit'],'independent':False})
reviews=[
('compact-immersion-prior','research/mathlib_foundations_peer_review/evidence/verification.json','research/mathlib_foundations_peer_review/REPORT.md'),
('compact-immersion-final-delta','research/mathlib_foundations_peer_review/evidence_compatibility_delta/verification.json','research/mathlib_foundations_peer_review/COMPATIBILITY_DELTA.md'),
('finite-regular-fiber','research/mathlib_foundations_peer_review_fibers/evidence/verification.json','research/mathlib_foundations_peer_review_fibers/REPORT.md'),
('relative-smooth-germ','research/mathlib_foundations_peer_review_germ/evidence/verification.json','research/mathlib_foundations_peer_review_germ/REPORT.md'),
('self-intersections-application','research/mathlib_foundations_peer_review/evidence_self/verification.json','research/mathlib_foundations_peer_review/REPORT_SELF.md'),
('compact-regular-stability','research/mathlib_foundations_peer_review_regular_stability/evidence/verification.json','research/mathlib_foundations_peer_review_regular_stability/REPORT.md'),
('coincidence-435','research/mathlib_foundations_peer_review/evidence_coincidence-435/verification.json','research/mathlib_foundations_peer_review/REPORT_COINCIDENCE.md'),
('coincidence-436','research/mathlib_foundations_peer_review/evidence_coincidence-436/verification.json','research/mathlib_foundations_peer_review/REPORT_COINCIDENCE.md'),
('countable-image-avoidance','research/mathlib_foundations_peer_review_countable_image/evidence/verification.json','research/mathlib_foundations_peer_review_countable_image/REPORT.md'),
('triple-self-stability','research/mathlib_foundations_peer_review/evidence_triple_self_stability_435/verification.json','research/mathlib_foundations_peer_review/triple_self_stability_REPORT.md'),
('proper-self-intersections','research/mathlib_foundations_peer_review/evidence_proper_self_intersections_435/verification.json','research/mathlib_foundations_peer_review/proper_self_intersections_REPORT.md'),
('relative-self-separation','research/mathlib_foundations_peer_review/evidence_relative_self_separation_435/verification.json','research/mathlib_foundations_peer_review/relative_self_separation_REPORT.md')]
for label,vp,rp in reviews:
 q=ROOT/vp;v=json.loads(q.read_text());assert v.get('pass',False),(label,'not pass')
 target=H/label;target.mkdir(exist_ok=True);shutil.copyfile(ROOT/rp,target/'REPORT.md')
 if q.stat().st_size<=50000:
  fn='verification.json';shutil.copyfile(q,target/fn);kind='complete original record'
 else:
  fn='verification-excerpt.json';keys=['pass','scope','sources','source_count','all_public_queries','public_query_count','query_count','axioms','runs','actual_recursive_header_count','tracked_hash_count','independent_review','toolchain','recorded_utc','hashes_unchanged']
  (target/fn).write_text(json.dumps({'record_kind':'Exact field excerpt; large per-header hash dictionaries omitted for size. Not the original full JSON.','original_record_path':vp,'original_full_record_sha256':sha(q),'retained_fields':{k:v[k] for k in keys if k in v}},indent=2)+'\n');kind='exact selected-field excerpt; omitted large old closure hash dictionaries'
 index.append({'role':'historical independent review','label':label,'original':vp,'original_sha256':sha(q),'original_report':rp,'original_report_sha256':sha(ROOT/rp),'bundle_record':str((target/fn).relative_to(P)),'record_format':kind,'pass':True,'reviewed_source_hashes':v.get('sources',{})})
(P/'HISTORY_INDEX.json').write_text(json.dumps({'note':'Historical records are preserved snapshots, not newly run audits. They contain original workspace paths. Excerpts are explicitly labelled and bound to full-original hashes. New portable verification is separate.','records':index},indent=2)+'\n')
(P/'README.md').write_text('''# Geometry foundations — portable checked source bundle

This is a small Lean source release of classical foundational results and reusable APIs developed during a larger geometry formalization. **The original four-dimensional Poincare/Casson/recognition project is not complete.** This bundle does not claim a new mathematical theorem, DET, a completed Whitney construction, or a solution of that original project.

It contains exactly **13 complete Lean source files**: 11 general modules, the Mathlib-only `Applications` specialization, and the `GeometryFoundations` import umbrella. There are **33 public declarations** (32 general + one application), listed in `DECLARATIONS.md` and `DECLARATIONS.json`. The source files are byte-for-byte copies of the accepted source snapshots; `SOURCE_SHA256.json` records their hashes.

The topics are uniform compact-family derivative bounds and immersion stability; finite regular fibers using within-derivatives; compact self-intersections; exact relative smooth-germ replacement; regular-zero/coincidence/self-coincidence stability; countable lower-dimensional image avoidance; compact triple avoidance; proper double-value finiteness on compact target sets; and protected relative self-separation. Each theorem retains its source's explicit hypotheses. In particular finite conclusions do not assert global finiteness on noncompact regions, and these results do not construct missing geometric inputs.

## Verify after extraction

Requires Python3.9+, Git, and the pinned Lean toolchain. For the normal self-contained Lake setup:

```sh
lake update
lake exe cache get
python3 verify.py
```

`lakefile.toml` and `lean-toolchain` pin Lean4.35.0 / Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. The verifier uses `lake env` to locate that environment, removes this package's pre-existing build paths, creates a fresh object directory, compiles all13 full sources and queries all33 public declarations. A compiled-module census must agree with the declaration list. Only `propext`, `Quot.sound`, and `Classical.choice` are accepted. Every source and distributed payload hash is checked before and after; target object fallback is rejected.

For an existing offline read-only dependency cache, use:

```sh
python3 verify.py --lean /path/to/official/bin/lean \\
  --library-path /path/to/mathlib/.lake/build/lib/lean:/path/to/its/dependency/lib/lean \\
  --mathlib-root /path/to/mathlib --output /new/evidence/directory
```

Include all required Mathlib package paths in the OS-specific path separator, or repeat `--library-path`. No path may contain a compiled object for one of the13 bundle modules. With `--mathlib-root`, the exact Git revision and clean tracked source state are checked. If an explicit cache is supplied without a source checkout, the report honestly records that the Mathlib revision could not be verified. The release round-trip uses the source checkout and checks its pin.

The check freshly rebuilds **this bundle only**, reusing existing Mathlib/package caches. It does not claim a full Mathlib rebuild or a complete new transitive library audit. Generated evidence and objects stay outside the immutable release manifest and are not included in this ZIP.

## Historical second-version evidence

The same13 source snapshots also passed the historical Lean4.36.0-rc1 / Mathlib **`fbc1661a327737928fe9d69b74f7deaa09eecfbc`** aggregate check. This is a **historical pinned snapshot**, not current Mathlib master (and not a claim for `4c71e7e7...`). To reproduce that optional version, use the explicit offline options with `--pin historical436`, the matching Lean executable, and that exact Mathlib checkout. The two configuration files in `versions/` describe a separate dependency workspace; do not overwrite the immutable baseline package configuration.

`history/author-{435,436}/` contains the original aggregate author results and axiom logs. `HISTORY_INDEX.json` links all independent reviews to original record/report hashes and reviewed source hashes. A few early records concern the earlier CompactImmersion proof elaboration; the final compatibility-delta review covers the current exact source. Large old per-header hash maps are omitted from explicitly labelled excerpts, not misrepresented as full records. The historical author checks are dual-version; most independent checks are4.35 only. No blanket independent4.36 acceptance is claimed.

## Reuse and upstream status

The source package is under Apache License2.0; see `LICENSE`. Proofs and API choices reuse Mathlib's existing results, and the package was developed with AI assistance. It is a local reusable candidate. Upstream maintainers may require naming, file-location, abstraction or proof changes; no submission, approval, acceptance or merge is promised by this release. A first PR is being handled separately, not included or represented as merged here.

No object files, caches, conversations, unfinished geometry sources or unpublished model branches are distributed. The accompanying release-level round-trip report (outside the ZIP) identifies the exact archive checksum and the actual extraction/fresh-validation result.
''')
with (P/'README.md').open('a') as f:
 f.write('\n## Relationship to the first PR\n\nThis remains the frozen standalone real-scalar Lean4.35 package. The separately prepared first PR now generalizes two declarations with the same names (`IsCompact.exists_pos_le_norm_apply` and `IsCompact.exists_pos_forall_injective_of_norm_sub_lt`). If those are merged upstream, this bundle must remove the duplicate definitions and consume the upstream API before it can be imported alongside that newer branch. This archive does not claim that the duplicate names coexist.\n')
(P/'NOTICE.md').write_text('''This package preserves the source snapshots and Apache2.0 license of the local geometry-foundations project. The proofs were developed with AI assistance and reuse Mathlib APIs. No mathematical novelty or upstream merge status is asserted. Original source authorship text, where present, is retained unchanged. Historical evidence retains its original scope and paths.\n''')
# verify.py is written independently and left intact by this packaging script.
assert (P/'verify.py').is_file()
files=sorted(p for p in P.rglob('*') if p.is_file() and p.name!='MANIFEST.sha256')
assert sum(p.suffix=='.lean' for p in files)==13
assert all(not any(x in p.name for x in ['.olean','.ilean','.ir','.trace']) for p in files)
(P/'MANIFEST.sha256').write_text(''.join(sha(p)+'  '+p.relative_to(P).as_posix()+'\n' for p in files))
archive=R/'geometry-foundations-20261018.zip'
with zipfile.ZipFile(archive,'w',zipfile.ZIP_DEFLATED,compresslevel=9) as z:
 for p in sorted(P.rglob('*')):
  if p.is_file():z.write(p,P.name+'/'+p.relative_to(P).as_posix())
with zipfile.ZipFile(archive) as z:
 assert z.testzip() is None
 assert len(z.namelist())==len(set(z.namelist()))
 assert all(not Path(n).is_absolute() and '..' not in Path(n).parts for n in z.namelist())
 assert sum(n.endswith('.lean') for n in z.namelist())==13
(R/'SHA256SUMS').write_text(sha(archive)+'  '+archive.name+'\n')
print(archive,archive.stat().st_size,sha(archive),flush=True)
