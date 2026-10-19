"""AUTHOR fresh complete source and native all-owned audit; old caches read-only."""
from pathlib import Path
import datetime
import hashlib
import json
import os
import re
import subprocess
import time

W = Path(__file__).resolve().parent
B = W.parent
MOD = 'HornGermRepresentatives'
SOURCE = W / (MOD + '.lean')
PEERS = [B / 'regular_family_germs_peer', B / 'regular_horn_face_pasting_peer']
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
read = lambda p: json.loads(Path(p).read_text())
locks = {}

def pin(p, expected=None):
    p = Path(p).resolve(strict=True)
    digest = sha(p)
    assert expected is None or digest == expected, str(p)
    assert str(p) not in locks or locks[str(p)] == digest
    locks[str(p)] = digest
    return digest

def freeze(folder):
    p = folder / 'FINAL_REVIEW_FREEZE.json'
    pin(p)
    f = read(p)
    for name, item in f['files'].items():
        q = Path(name)
        pin(q if q.is_absolute() else folder / q,
            item['sha256'] if isinstance(item, dict) else item)
    return len(f['files'])

freeze_counts = {p.name: freeze(p) for p in PEERS}
for p in [W / 'SOURCE_FREEZE.json', W / 'TARGET.md', Path(__file__)]:
    pin(p)
sf = read(W / 'SOURCE_FREEZE.json')['sources'][MOD]
pin(SOURCE, sf['sha256'])
assert not any(x in SOURCE.read_text() for x in ['sorry', 'admit', 'axiom '])
EV = W / 'evidence'
EV.mkdir(exist_ok=False)
OBJ = EV / 'objects'
OBJ.mkdir()
cfg = read(PEERS[1] / 'evidence/environment.json')
paths = [p / 'evidence/objects' for p in PEERS]
paths += [Path(p) for p in cfg['LEAN_PATH'].split(':')
          if not Path(p).is_relative_to(B / 'regular_horn_face_pasting')]
paths = list(dict.fromkeys(p for p in paths if not p.is_relative_to(W)))
assert all(not (p / (MOD + '.olean')).exists() for p in paths)
cfg.update(cwd=str(W), LEAN_PATH=':'.join(map(str, [OBJ, *paths])),
           scope='AUTHOR fresh1 actual compatible standard-face germ representatives; '
                 'two exact internal peer prerequisites; historical provisional unchanged',
           own_prefix_initially_empty=True, author_or_development_target_fallback=False,
           formal_prerequisites_all_accepted=False)

def save(name, value):
    (EV / name).write_text(json.dumps(value, indent=2) + '\n')

save('environment.json', cfg)
pin(EV / 'environment.json')
tool = cfg['tool']
pin(tool)
env = {k: v for k, v in os.environ.items() if k in
       ['PATH', 'HOME', 'USER', 'LOGNAME', 'TMPDIR', 'TMP', 'TEMP', 'LANG', 'LC_ALL', 'LC_CTYPE', 'TZ']}
env['LEAN_PATH'] = cfg['LEAN_PATH']
runs = []

def run(label, input_path, output=None):
    argv = [tool, '-DautoImplicit=false', '-DmaxHeartbeats=8000000']
    argv += ['--root=' + str(W), str(input_path), '-o', str(output)] if output else ['--stdin']
    t = time.monotonic()
    r = subprocess.run(argv, cwd=W, env=env, input=None if output else input_path.read_text(),
                       text=True, capture_output=True, timeout=300)
    text = r.stdout + r.stderr
    log = EV / (label + '.log')
    log.write_text(text)
    runs.append(dict(label=label, argv=argv, seconds=time.monotonic() - t,
                     exit_code=r.returncode, input_sha256=sha(input_path), log_sha256=sha(log),
                     output_bytes=len(text.encode()), object_sha256=sha(output) if output and output.exists() else None))
    save('runs.json', runs)
    print(label, r.returncode, len(text.encode()), flush=True)
    assert r.returncode == 0 and not re.search(r'warning:|error:|sorryAx', text), text[-15000:]
    if output:
        assert not text
    return text

def loader(text):
    return dict(line.split('\t', 2)[1:] for line in text.splitlines() if line.startswith('LOAD\t'))

prior = EV / 'PriorLoader.input'
prior.write_text('''import RegularFamilyGerms
import RegularHornFacePasting
import Lean
open Lean Elab Command in
run_cmd do
 for m in (←getEnv).header.moduleNames do
  liftIO <| IO.println s!"LOAD\\t{m}\\t{←findOLean m}"
''')
old = loader(run('prior-loader', prior))
assert MOD not in old
assert old['RegularFamilyGerms'] == str(PEERS[0] / 'evidence/objects/RegularFamilyGerms.olean')
for m in ['HornFaceCoordinates', 'RegularHornFacePasting']:
    assert old[m] == str(PEERS[1] / 'evidence/objects' / (m + '.olean'))
assert 'LashofHandleContract' in old and not any(m.endswith('.LashofHandleContract') for m in old)
banks = []
for p in PEERS:
    bp = p / 'evidence/inherited-source-object-pairs.json'
    pin(bp)
    banks.append((str(bp), read(bp)))
fresh = {}
for dirname in ['regular_family_germs', 'regular_horn_face_pasting']:
    p = B / dirname / 'SOURCE_FREEZE.json'
    pin(p)
    for key, item in read(p)['sources'].items():
        source = Path(item.get('path', item.get('source', key))) if isinstance(item, dict) else Path(key)
        fresh[source.stem] = (source, item['sha256'] if isinstance(item, dict) else item)
pairs = {}
for m, selected in old.items():
    physical = str(Path(selected).resolve(strict=True))
    digest = pin(physical)
    if m in fresh:
        source, expected = fresh[m]
        assert locks.get(physical) == digest
        assert any(physical == str((p / 'evidence/objects' / (m + '.olean')).resolve()) for p in PEERS)
        provenance = 'EXACT_FROZEN_INTERNAL_PEER_TARGET_OBJECT'
    else:
        matches = [(name, bank[m]) for name, bank in banks if m in bank and digest in
                   [bank[m].get(k) for k in ['object_sha256', 'sha256_before', 'object_sha256_before', 'sha256']]]
        assert matches, ('unbound old module', m, physical)
        name, row = matches[0]
        source, expected = Path(row['source']), row['source_sha256']
        provenance = dict(bank=name, inherited=row.get('provenance'))
    pin(source, expected)
    pairs[m] = dict(selected_object=selected, physical_object=physical,
                    source=str(source), source_sha256=expected,
                    object_sha256=digest, provenance=provenance)
save('inherited-source-object-pairs.json', pairs)
audit = EV / 'AllOwned.input'
audit.write_text('''import HornGermRepresentatives
import Lean
open Lean Elab Command in
run_cmd do
 let env := (←getEnv).setExporting false
 let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
 for m in env.header.moduleNames do
  liftIO <| IO.println s!"LOAD\\t{m}\\t{←findOLean m}"
 for (n,ci) in env.constants.toList do
  if let some i := env.getModuleIdxFor? n then
   let m := env.header.moduleNames[i.toNat]!
   if m == `HornGermRepresentatives then
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
     throwError "Rejected declaration {n}"
    let axs ←collectAxioms n
    unless axs.all allowed.contains do throwError "Forbidden axioms {n}: {axs}"
    liftIO <| IO.println s!"DECL\\t{m}\\t{n}\\t{n.isInternalDetail}\\t{isPrivateName n}\\t{axs.toList}"
#check @LashofHornGermRepresentatives.exists_representative_horn_of_double_faces
#check @LashofHornGermRepresentatives.exists_horn_germ_of_double_faces
example : ∃ G : LashofRegularGerms.Germ
    (LashofSimplexHornPair.horn 0 (0 : Fin 2)) ℝ ℝ ({0} : Set ℝ),
    ∀ j : {j : Fin 2 // j ≠ (0 : Fin 2)},
      LashofRegularGerms.reparam G
        (LashofHornFaceCoordinates.faceInHorn j.val j.property) =
      LashofRegularGerms.germ
        (LashofRegularGerms.inclusion (P := LashofHornFaceCoordinates.Face 0)
          (⊤ : TopologicalSpace.Opens ℝ) (fun _ _ => trivial)) :=
  LashofHornGermRepresentatives.exists_inclusion_horn_germ 0 0 ⊤ (fun _ _ => trivial)
''')
for p in [prior, audit]:
    pin(p)
save('hashes-before.json', locks)
run(MOD, SOURCE, OBJ / (MOD + '.olean'))
text = run('native-all-owned', audit)
actual = loader(text)
assert set(actual) == set(old) | {MOD}
assert actual[MOD] == str(OBJ / (MOD + '.olean'))
assert all(actual[m] == p for m, p in old.items())
decls = []
for line in text.splitlines():
    if line.startswith('DECL\t'):
        _, m, name, internal, private, axs = line.split('\t')
        decls.append(dict(module=m, name=name, internal=internal == 'true', private=private == 'true', axioms=axs))
assert decls and len({r['name'] for r in decls}) == len(decls)
after = {p: sha(p) for p in locks}
assert after == locks
save('hashes-after.json', after)
save('actual-loader.json', actual)
save('all-owned.json', decls)
v = dict(status='AUTHOR_FRESH1_ALL_OWNED_PASS', pass_=True,
         source_order=[MOD], sources={MOD: dict(path=str(SOURCE), sha256=sha(SOURCE), lines=len(SOURCE.read_text().splitlines()))},
         fresh_whole_sources=1, whole_source_zero_diagnostics=True,
         all_owned_count=len(decls), ordinary_public=sum(not r['internal'] and not r['private'] for r in decls),
         private_count=sum(r['private'] for r in decls), internal_including_private=sum(r['internal'] for r in decls),
         standard_three_axioms_only=True, strict_safety=True, all_generated_private_included=True,
         actual_loader_count=len(actual), inherited_source_main_pairs=len(pairs), tracked_hashes=len(locks),
         all_hashes_fixed=True, exact_internal_peer_prerequisite_freeze_counts=freeze_counts,
         own_prefix_initially_empty=True, target_author_development_fallback=False,
         rawface_three_additional_reference_status='inherited source/main snapshots only; no fresh rebuild or acceptance upgrade',
         quotient_relation_one_common_uniform_spatial_neighborhood=True,
         all_faces_may_have_different_representative_domains=True,
         compatibility_only_ordinary_double_face_quotient_equalities=True,
         actual_whole_horn_regular_family_and_quotient_class_produced=True,
         zero_dimension_nonempty_real_inclusion_example_checked=True,
         full_B_general_restriction_Kan_S2_Poincare_claimed=False,
         generic_factorization_opposite_acceptance_pending=True,
         old_library_rebuilt_or_acceptance_upgraded=False,
         Git_writes=False, tool_version=subprocess.check_output([tool, '--version'], env=env, text=True).strip(),
         runs=runs, finished_utc=datetime.datetime.now(datetime.timezone.utc).isoformat())
v['pass'] = v.pop('pass_')
save('verification.json', v)
print(json.dumps({k: v[k] for k in ['status', 'all_owned_count', 'actual_loader_count', 'tracked_hashes']}, indent=2))
