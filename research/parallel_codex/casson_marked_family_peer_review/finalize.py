"""Verify final evidence consistency and freeze the delivery; all writes local."""
from pathlib import Path
import hashlib,json,subprocess,sys
R=Path(__file__).resolve().parent;ROOT=R.parents[2];E=R/'evidence-independent-fresh5-r2'
def read(p):return json.loads(p.read_text())
def sha(p):
 h=hashlib.sha256()
 with p.open('rb') as f:
  for b in iter(lambda:f.read(1048576),b''):h.update(b)
 return h.hexdigest()
def save(p,v):p.write_text(json.dumps(v,indent=2,ensure_ascii=False)+'\n')
v=read(E/'verification.json');assert v['pass'] and v['independent_review'] and v['hashes_unchanged'] and v['loader_overlay_unchanged']
assert v['fresh_source_count']==5 and v['all_public_count']==66 and v['compiled_declaration_count']==100
subprocess.run([sys.executable,'-B',str(R/'record-body-review.py')],check=True)
bodies=read(E/'proof-body-audit.json');compiled=read(E/'compiled-declarations.json');pub=read(E/'public-census.json');ax=read(E/'axioms-by-declaration.json');non=read(E/'nonpublic-axioms-by-declaration.json')
aligned=[]
for row in bodies['entries']:
 ns='Poincare4D.CassonMarkedFamily.' if row['module']=='MarkedCappedChildren' else 'Poincare4D.CassonGeneralConsumer.'
 matches=[d for d in compiled if d['module']==row['module'] and (d['name']==ns+row['name'] if not row['private'] else d['name'].endswith('.'+ns+row['name']) and d['private']=='true')]
 assert len(matches)==1,(row,matches)
 d=matches[0];assert d['name'] in (non if row['private'] else ax)
 aligned.append(dict(module=row['module'],source_name=row['name'],compiled_name=d['name'],private=row['private'],body_review='PASS',axioms=(non if row['private'] else ax)[d['name']]))
assert len(ax)==66 and len(non)==34 and set(ax)|set(non)=={d['name'] for d in compiled}
assert all(set(a)<={'propext','Classical.choice','Quot.sound'} for a in list(ax.values())+list(non.values()))
save(E/'source-compiled-review-alignment.json',aligned)
# The primary root verification is a byte-identical copy of the actual independent run.
for name in ['verification.json','environment.json','source-freeze.json']:(R/name).write_bytes((E/name).read_bytes())
gatehash=sha(E/'verification.json')
F=R.with_name('casson_finite_standard_pair_peer_review')/'evidence-independent-fresh4-r3'
status=f'''PASS — independent fresh5/all66 audit complete.

- Five complete original sources freshly compiled with official Lean 4.35.0; zero source diagnostics.
- Measured public counts: 9 + 20 + 14 + 7 + 16 = 66. All 100 compiled declarations, including four private helpers and 30 generated internal declarations, pass the axiom restriction.
- Original explicit zero-child parent attachments, complete outer marking, both quotient legs and inverse checked. Nonzero finite cases are inhabited.
- {v['tracked_hash_count']:,} tracked hashes and {v['loader_sidecar_link_count']:,} reused object/sidecar links unchanged.
- Accepted scope: arbitrary finite-parent child replacement; original marked standard pair when parent count is one. Arbitrary-parent standardness and infinite Casson results remain outside this result.

Actual independent evidence: [verification.json](evidence-independent-fresh5-r2/verification.json), SHA-256 `{gatehash}`.
The first attempt's reviewer-only nonpublic-name failure is retained in [ATTEMPTS.md](ATTEMPTS.md).
All writes were confined to this peer directory. Stopped after the requested audit.
'''
(R/'STATUS.md').write_text(status)
rows='\n'.join('| `'+Path(p).name+'` | `'+h+'` |' for p,h in v['sources'].items())
report=f'''PASS — independent acceptance of the five complete originals, fresh5/all66.

The decisive [independent verification](evidence-independent-fresh5-r2/verification.json) has SHA-256
`{gatehash}`. Each whole original was compiled directly from its frozen original path with official Lean 4.35.0,
commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, into an initially empty target overlay.
All five builds exited 0 with zero diagnostic bytes. Author fresh9/all85 evidence was used only as an index.
No author object of any of these five sources was available to the loader.

`markedCappedChildrenReplacement parentSign childSign` is accepted for every finite parent count.
It maps the existing `CappedChildrenSource` to the existing `ZeroFilled parentSign`, whose literal parent leg is
`explicitAttachMap parentSign (fun _ => 0)`. Every source child is the actual one-kink
`FiniteSingleCancellation.Filled (childSign i)`, including its actual zero-child filling. Every parent point,
and therefore every parameter of its complete original corrected outer marking, is preserved.

The construction was checked through every body in all 600 source lines, including all four private helpers:

- The actual zero-kink quotient is covered by its outside inclusion: its absent local-patch case is eliminated by `Fin.elim0`.
  The genuine quotient homeomorphism sends the complete corrected outer marking to the literal radius-4 base and unchanged normal point.
- `childReplacement` takes only the one-kink sign. It composes the accepted original marked pair, positive base-radius rescaling 8 to 4,
  and the actual zero-kink homeomorphism inverse. The rescaling has the identity on its entire radius-1/8 closed normal-disk factor.
  `traceRescale` preserves the literal longitude coordinate. `explicitAttachMap_rescale` applies the same parent tube to equal longitude/normal products.
  Its statement and the independent contract include every longitude and every closed normal-disk point, with an explicit rim witness.
- The sigma block maps preserve indices, prove both inverse laws fiberwise, and use `continuous_sigma` in both directions.
  Both actual adjunction legs commute: the child equation is `childReplacement_mark`; the parent equation is `explicitAttachMap_rescale`.
  The inherited `adjunctionHomeomorph` was read through its private quotient lift, both coherence cases, both quotient-induction inverse proofs,
  and both continuity proofs. Independent examples check the inverse on the whole parent leg and whole child leg, and both global inverse laws.
- `exists_two_level_one_kink_marked_pair` composes this real replacement with the accepted parent producer only at parent count one.
  The same homeomorphism preserves all original outer parameters, for either parent and child sign.
  Elaborated telescopes have exactly one sign input for `childReplacement`, exactly `n` and the two sign functions for the replacement,
  and exactly the two sign functions for the one-parent-kink theorem, with no universe parameters or hidden framing/homeomorphism certificate.
- In the earlier general batch, `finiteTrace` is a genuine homeomorphism between entire embedded traces derived from the actual setwise pair.
  Its family consumer changes the host attachments to `f ∘ finiteTrace.symm`. The arbitrary-count producer explicitly requires actual `H`, `t`,
  `hmark` and `hhost`; it supplies no unconditional arbitrary-kink cancellation. The compactness, separation and parent embedding proofs use
  actual sigma continuity, injectivity and disjoint explicit tubes. The concrete one-kink source is inhabited; the independent contract additionally
  constructs an inhabited parent-count-two example and checks two distinct child indices.
- `ExplicitZeroChildComparison` changes corrected/raw zero-child markings while fixing the SAME explicit parent maps and every whole piece.
  Its raw finite pair is setwise. It does not identify the older chosen `FiniteKinkActualChildren.attachMap` or `CandidateTargets` tubes.

The [compiled census](evidence-independent-fresh5-r2/compiled-declarations.json) measures 100 declarations:
66 public, four private helpers and 30 generated internal declarations. Public counts by file are **9 / 20 / 14 / 7 / 16**;
all 66 match the written public declarations exactly, with no extra generated public declarations.
Every public declaration has its own transitive [axiom result](evidence-independent-fresh5-r2/axioms-by-declaration.json).
All 34 nonpublic declarations were also audited by actual environment `Name`, including the four private helpers.
The union is exactly `propext`, `Classical.choice`, `Quot.sound`. No fresh source contains uncommented
`sorry`, `admit`, `sorryAx`, new `axiom`, `unsafe` or `implemented_by`.
The exhaustive [body review](evidence-independent-fresh5-r2/proof-body-audit.json) and
[source/compiled alignment](evidence-independent-fresh5-r2/source-compiled-review-alignment.json) account for all 70 written declarations.

Reuse is exact and read-only: four independently fresh finite-pair modules plus 6,829 inherited modules from the accepted complete
[finite fresh4-r3 overlay](../casson_finite_standard_pair_peer_review/evidence-independent-fresh4-r3/verification.json),
whose verification SHA-256 is `{sha(F/'verification.json')}`. The latter consist of 6,828 accepted torus-r4 closure modules and StandardMarkedBall.
For every reused module, the actual recursive source path/hash, resolved object, complete selected sidecar set and overlay targets were compared
with fresh4-r3; the inherited objects and source hashes were additionally matched to the recorded torus-r4 or StandardMarkedBall evidence.
The actual torus freeze and official executable match those accepted runs. Pinned reference prerequisites and libraries were reused, not rebuilt.

All **{v['actual_header_source_count']:,}** recursively resolved real headers, including implicit Init, match the actual compiled loader inventory.
The only explicit `LEAN_PATH` is this review's complete overlay; every loaded module resolves there. Lean's official builtin path is its normal
implicit suffix. All **{v['loader_sidecar_link_count']:,}** reused object/sidecar links are unchanged.
All **{v['tracked_hash_count']:,}** tracked source, actual object, loader sidecar, package configuration, executable, runner and provenance hashes
agree before and after. Selected configurations also match the accepted finite review's hashes. Each executed Lean input has a recorded before/after hash.
See [runs.json](evidence-independent-fresh5-r2/runs.json), [environment.json](evidence-independent-fresh5-r2/environment.json),
[cache-reuse.json](evidence-independent-fresh5-r2/cache-reuse.json), the actual loader paths, both overlay maps, both full hash maps,
and [fresh-object-hashes.json](evidence-independent-fresh5-r2/fresh-object-hashes.json). The endpoint contract passed preflight and final execution.

The first attempt's additional nonpublic probe failed on reviewer-generated private-name syntax after all five builds and all 66 public checks passed.
It is preserved without a PASS claim. The corrected name-based collector passed preflight, then the successful gate repeated every original build
from a new empty overlay. [ATTEMPTS.md](ATTEMPTS.md) records the distinction; no mathematical source was changed.

Complete original source hashes (byte-identical evidence copies are in `frozen-sources/`):

| Source | SHA-256 |
| --- | --- |
{rows}

`DELIVERY-SHA256.json` hashes all delivered regular audit artifacts and complete logs; mutable terminal orchestration files are excluded.
Symlink targets are covered by the explicit overlay and selected-artifact manifests. Root `verification.json` is a byte-identical copy of the actual successful independent run.

Accepted scope is finite child replacement with original explicit attachments and the original marked standard pair for a one-kink parent.
This proves neither arbitrary-parent standardness, older chosen-tube identification, infinite Casson standardness, DET, nor the original Poincare theorem.
All writes remained in this peer directory. No agents, other task messages, Codex/Claude CLI workers or further research tasks were used. The requested audit is complete.
'''
(R/'REPORT.md').write_text(report)
manifest={str(p.relative_to(R)):sha(p) for p in sorted(R.rglob('*')) if p.is_file() and not p.is_symlink() and 'terminal_round1' not in p.relative_to(R).parts and p.name!='DELIVERY-SHA256.json'}
save(R/'DELIVERY-SHA256.json',manifest)
assert (R/'verification.json').read_bytes()==(E/'verification.json').read_bytes()
print('DELIVERED',len(manifest),'regular artifacts; gate SHA-256',gatehash)
