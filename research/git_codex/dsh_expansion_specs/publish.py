import datetime, hashlib, json, subprocess, sys
from pathlib import Path

C = Path('/Users/zeng/Lean4D-worktrees/codex')
I = Path('/Users/zeng/Lean4D-worktrees/integration')
S = C / 'research/git_codex/dsh_expansion_specs'
sys.path.insert(0, str(I / 'tools'))
from proof_orchestrator.core import Engine

def git(*args):
    return subprocess.check_output(['git', *args], cwd=I, text=True).strip()

common = '''
## Shared execution and acceptance contract

The full goal remains unconditional Freedman topological 4D Poincare, not smooth Poincare. This scoped task does not complete that theorem. No sorry/admit/sorryAx/custom unproved mathematical axiom, unsafe/partial/implemented_by shortcuts or weakened output. All original centers and literal chart definitions must be preserved.

Do not write into another worktree, shared task state, reference source or cached bank. No agents or recursive model calls, downloads, credentials changes, public push, reset/clean/history replacement. Own-worktree temporary build output may be under the assigned scope or own .lake; commit only scoped source/evidence and scope-local HANDOFF.md. Work is bounded to 20 minutes / 40 steps / 80,000 output tokens, with no automatic retry. Preserve meaningful partial proofs and exact remaining goals on a bound; a runtime limit is not a mathematical refutation. Existing Desktop tasks remain independently owned.

Official tool is /Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/toolchains/lean-4.35.0-darwin_aarch64/bin/lean (4.35.0, executable SHA d1d9c26a539f54fe839d2aa7760bf1ac1dd76a30b26e2c9684bebf2900038fcf). The actual immutable compiler/source/native closure must be recorded. Freeze and compile complete new sources into EMPTY own target prefixes, with only frozen accepted old prefixes behind them; inspect the actual loader. Audit every new owned stored/indexed declaration, including private/generated names, for standard-three transitive axioms and strict safe flags. Do not call a development compile independent acceptance. Reuse the repo tools/lean_check.py with an explicit scope-owned environment JSON where useful; retain its actual warnings and provenance limitations, and do not substitute its PASS label for missing evidence. For richer source/native manifests see the frozen author/peer gate scripts referenced by the task. Root supplies independent review and actual integration after handoff; do not self-mark MERGED.

Use explicit local commit identity DeepSeek proof engineer <deepseek@local.invalid>. First commit the scoped result/evidence, then a separate handoff commit recording the actual first SHA, exact theorem scope, source hashes, compile/axiom outcomes and open obligations. No guessed SHAs or git add -A. A reviewer commits its review rather than claiming authorship of copied input proofs.
'''

spec13 = (S / 'DS013.md').read_text().replace('PREPARED SPECIFICATION, not a proof or acceptance. Root owns publication and launch.', 'READY mathematical task; not a proof or acceptance. Root owns publication and launch.')
spec14 = '''# DS014 — independent punctured-family acceptance

Owner: DeepSeek CLI, worktree /Users/zeng/Lean4D-worktrees/deepseek-5, branch agent/deepseek-5.
Write scope ONLY research/git_deepseek/DS-014-punctured-family-review/.
State READY for independent review. This is independent of original-end coordinates and index generalization, and it does not replace those proof tasks.

## Exact immutable inputs

Codex-authored PuncturedRadialStemFamily.lean (172 lines), source commit 89cc0a37998e96aceb0e9308c29edaf160a1a5b7, SHA a605f5481cc6024dc13fc21e2b622de42c08b02a8c7e275eb6af1ce2bd36fac9; author FINAL b783975edc81d13bc80e77dcc2bf3eca4af00e2dc462ea7bd95b39a6dd16ea05. Scope /Users/zeng/Lean4D-worktrees/codex/research/git_codex/punctured_radial_stem_family/.

PuncturedRegularRayFamily.lean (87 lines), source commit 2cd172367e393581bce5b6269c93685315153815, SHA 07a9a5615417514a06a2efa9942348cb05764bf5944224106fd99905b5d33b7f; author FINAL 3db7e2c64eef5b72168e38290a5a3b6d1e38a4027ff3b2542b1251027fc009dd. Scope /Users/zeng/Lean4D-worktrees/codex/research/git_codex/punctured_regular_ray_family/.

The two input scopes are read-only. Review exact source from Git and match physical frozen source. Copy unchanged input sources under your own review scope for fresh compilation, preserving author credit. The expected fresh target declaration counts are 21 and 6 (27 total); enumerate independently rather than trusting the number.

## Precise semantic obligations

For P0 = R4 minus {0}, original q:Nat -> P0 with finite every positive-norm superlevel and pairwise distinct positive rays, actual stems (0,2]q_i are closed IN P0, pairwise disjoint and locally finite. DS003 must actually supply open disjoint locally finite thickenings containing those stems and bounded by 3 norm(q_i). The second source actually builds the literal RegularRayChart P0 3 family with exact center q_i, whole range in that bound, pairwise disjoint whole ranges, and locally finite whole ranges; it then fills the unchanged AnchoredFlatChartFamily structure. Check the actual infinite q_n=(a,a^2,0,0), a=1/(n+1), not just an empty fixture. No hidden desired corridors/charts/homeomorphisms, no confusion between locally finite in P0 and in all R4, and no claim of arbitrary indices, ambient radialization, original-manifold transport, whole prescribed holes or S2.

Accepted prerequisites: DS003 L1 d5dd0eb8 and actual PureEndCorridor single-stem L1 b8fb3f3fbc2e1e1448144fcf01682737bda731b0. PureEnd source SHA b6bd84f670bc55a20d95c6f40f1a538177b73fa02c3106d6391e6c02b2dc15c6; independent peer FINAL edd751a8c2ab8f3e7aeda73e1208c72419148360258c4b4028c8740012a5a38e. Do not misread old author pending labels as current status; inspect actual accepted receipts on integration.

## Fresh gate

Compile both targets, stem first then family, with your EMPTY fresh target prefix first. Read-only old prefixes: /Users/zeng/Lean4D-worktrees/codex/research/git_codex/pure_end_corridor_peer/formal_02/objects and /Users/zeng/Lean4D-worktrees/codex/research/git_codex/pure_end_corridor_peer/formal_01/old_objects. The latter contains accepted DS003CorridorsReview and exact old aliases. Do NOT put either author's stem/family object prefix on LEAN_PATH. Independent source/main/native provenance controls are available in the two author ledgers and accepted single-stem peer ledgers. Exact old objects, native families, source hashes and frozen bank inputs must remain unchanged before/after. Their actual 277-reference safety-exception overlap is expected empty, but verify rather than relabeling any reference.

Return an independent PASS or exact actionable failure, with scope boundaries and reproducible kernel evidence, then commit review/handoff only in your own branch. No edits to the proofs under review. Root decides integration after this independent result and a fresh integration check.
'''
spec15 = '''# DS015 — genuine arbitrary-index punctured chart family

Owner: DeepSeek CLI, worktree /Users/zeng/Lean4D-worktrees/deepseek-6, branch agent/deepseek-6.
Write scope ONLY research/git_deepseek/DS-015-generic-punctured-family/.
State READY. Prove a new generic-index producer from accepted DS003 and PureEndCorridor; do NOT wait for DS014 and do NOT import the pending PuncturedRadialStemFamily or PuncturedRegularRayFamily modules. Their frozen source is a proof-development reference with Codex credit, not an accepted dependency. Generalize the elementary arguments in a NEW namespace and compile every copied/generalized proof yourself.

## Exact target

Let E4=EuclideanSpace R (Fin 4), P0=({0}^c:Set E4), q:ι->P0, for arbitrary ι:Type*. Assume (1) every epsilon>0 has finite {i | epsilon <= norm(q_i)}, and (2) for i!=j and a>0, q_i != a*q_j. Construct an actual family R:ι->LashofTubeAssembly.AnchoredFlatChartFamily.RegularRayChart P0 3 with:
  every R_i.center=q_i;
  range R_i.F subset {x | norm(x)<3*norm(q_i)};
  pairwise disjoint WHOLE ranges;
  LocallyFinite (fun i => range R_i.F).
Also construct the SAME literal AnchoredFlatChartFamily P0 3 ι with original p=q and the same bounds/disjointness/local finiteness. This includes the Countable specialization needed by the original consumer. Do not add Infinite/Nonempty, supplied desired charts/corridors or a circular local-finiteness hypothesis. No repeated enumeration or dummy centers.

## Route and dependencies

The existing Nat-index stem proof uses no arithmetic/recursion in its index: for x!=0 choose norm(y)>norm(x)/2, any meeting stem forces norm(q_i)>=norm(x)/4; apply the given finite-superlevel hypothesis. Individual (0,2]q closedness and separation are pointwise. DS003 exists_locallyFinite_disjoint_open_thickenings already supports arbitrary ι, and PureEndCorridor.exists_regular_in_radial_corridor is pointwise. Reassemble these actual outputs and literal toRayTubeChart/toAnchoredFlatChartFamily constructors. Choose the direct arbitrary-index proof, not the more cumbersome Nat-dummy route.

Read-only references: /Users/zeng/Lean4D-worktrees/codex/research/git_codex/punctured_radial_stem_family/sources/PuncturedRadialStemFamily.lean (SHA a605f5481cc6024dc13fc21e2b622de42c08b02a8c7e275eb6af1ce2bd36fac9) and /Users/zeng/Lean4D-worktrees/codex/research/git_codex/punctured_regular_ray_family/sources/PuncturedRegularRayFamily.lean (SHA 07a9a5615417514a06a2efa9942348cb05764bf5944224106fd99905b5d33b7f). Their author commits are 89cc0a37998e96aceb0e9308c29edaf160a1a5b7 and 2cd172367e393581bce5b6269c93685315153815. Credit this derivation in docstring and HANDOFF; do not edit their files or claim the Nat proof as your invention.

Only proof imports beyond Mathlib should be accepted PureEndCorridor and DS003CorridorsReview (plus accepted literal structures inherited by them). Accepted receipts: integration coord/milestones/CX-PURE-END-CORRIDOR-INTEGRATION/L1_ACCEPTED.json (b8fb3f3f) and coord/milestones/DS-003-DISJOINT-CORRIDORS/L1_ACCEPTED.json (d5dd0eb8). Read-only old prefixes: /Users/zeng/Lean4D-worktrees/codex/research/git_codex/pure_end_corridor_peer/formal_02/objects plus /Users/zeng/Lean4D-worktrees/codex/research/git_codex/pure_end_corridor_peer/formal_01/old_objects. Do not import either pending Nat family module from a live prefix. Use own fresh GenericPuncturedRayFamily module and all-owned audit.

Nonvacuity: actual Fin 2 with distinct coordinate directions e0/e1 and the empty-index boundary; optionally an actual infinite calibration by the existing a/a^2 formula with freshly proved generic hypotheses. A finite test alone does not establish the generic theorem, and no desired family may be supplied as its premise. No radialization/homeomorphism of original centers, original-puncture transport, prescribed whole-hole compatibility, or complete S2 claim belongs here.
'''

items = [
 ('DS-013-END-CENTER-CONTROL', 4, 'DS-013-end-center-control', spec13, (S/'DS013-prompt.txt').read_text(), ['Mathlib compactness and local finiteness, accepted frozen reference bank']),
 ('DS-014-PUNCTURED-FAMILY-REVIEW', 5, 'DS-014-punctured-family-review', spec14, 'Independently review the exact two frozen Codex source modules under the published contract. Actually compile both complete modules in an empty own prefix and audit all owned declarations. Read and execute the contract, not merely summarize it. Do not edit the source under review. Produce a scoped semantic verdict plus fresh kernel/provenance evidence and two Git review/handoff commits.', ['DS-003-DISJOINT-CORRIDORS','CX-PURE-END-CORRIDOR-CONSUMER']),
 ('DS-015-GENERIC-PUNCTURED-FAMILY', 6, 'DS-015-generic-punctured-family', spec15, 'Implement the genuine arbitrary-index producer in the published contract. Reuse the mathematical argument with author attribution, but prove generic stems and family in your own fresh source using only accepted DS003 and PureEndCorridor, with no imports of the pending Nat-family modules. Do not ask another agent or manufacture dummy centers. Compile and audit actual new proofs, then create scoped proof/handoff commits.', ['DS-003-DISJOINT-CORRIDORS','CX-PURE-END-CORRIDOR-CONSUMER']),
]
e = Engine(I/'coord/orchestrator/config.json')
with e.lock():
    assert not git('diff','--name-only') and not git('diff','--cached','--name-only')
    paths=[]
    for task,n,scope,spec,prompt,deps in items:
        assert task not in e.state.get('external_reservations',{})
        for dep in deps:
            if dep in e.state.get('external_reservations',{}):
                assert e.state['external_reservations'][dep]['status']=='MERGED', dep
        rel=f'coord/tasks/{task}.md'; path=I/rel; assert not path.exists(); path.write_text(spec+common); paths.append(rel)
        pr=f'coord/handoffs/{task}-launch.txt'; (I/pr).write_text(f'Read {I/rel} (authoritative integration contract) and the shared project rules. Work exclusively in /Users/zeng/Lean4D-worktrees/deepseek-{n} on branch agent/deepseek-{n}.\n\n'+prompt+common);paths.append(pr)
        e.state.setdefault('external_reservations',{})[task]={'owner':'deepseek','execution_environment':'isolated_bounded_cli','state':'READY','status':'READY','proof_accepted':False,'worktree':f'/Users/zeng/Lean4D-worktrees/deepseek-{n}','branch':f'agent/deepseek-{n}','allowed_paths':[f'research/git_deepseek/{scope}/'],'task_ids':[task],'contract':rel,'dependencies':deps,'contract_sha256':hashlib.sha256(path.read_bytes()).hexdigest(),'runtime_bounds':{'seconds':1200,'steps':40,'output_tokens':80000,'request_tokens':24000,'automatic_retry':False},'next_step':'Root creates isolated worktree and starts a bounded existing-route dsh worker; no Desktop duplicate claim.'}
    subprocess.run(['git','add','--',*paths],cwd=I,check=True)
    subprocess.run(['git','-c','user.name=Codex proof engineer','-c','user.email=codex@local.invalid','commit','-q','-m','coord: assign three disjoint bounded DeepSeek proof and review tasks'],cwd=I,check=True)
    contract_commit=git('rev-parse','HEAD')
    for task,*_ in items:e.state['external_reservations'][task]['contract_commit']=contract_commit
    e.event('bounded_deepseek_expansion_published',tasks=[x[0] for x in items],contract_commit=contract_commit)
    e.save()
    print('PUBLISHED',contract_commit,'STATE',git('rev-parse','HEAD'),flush=True)
