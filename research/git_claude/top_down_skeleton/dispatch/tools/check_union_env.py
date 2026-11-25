#!/usr/bin/env python3
"""Lead tool: independent check of a union environment that a worker assembled from several accepted environments.

usage: check_union_env.py <union environment.json> <session start, e.g. 2026-11-25T05:19:32Z> <worker scope root>
                          <predecessor environment.json> ...

Lean (4.35, `SearchPath.findWithExt`) resolves a module `A.B.C` in the FIRST search-path entry that has a directory `A`
or a file `A.olean`, and reads `A/B/C.olean` there with no fallback to later entries. It does not check that an imported
object is the one its importers were compiled against. So a union environment is only sound if every module of every
predecessor's import closure resolves to the same bytes as in that predecessor's own (accepted, gated) environment.

Checks, without running Lean:
 1. every union path entry is an entry of some predecessor, or lies inside the worker scope;
 2. an entry inside the worker scope is either an `objects` directory (the worker's own builds) or holds nothing but
    symbolic links whose targets lie outside the worker scope;
 3. no object file that the union resolves, outside the worker's `objects`, was modified after the session start;
 4. for each predecessor P: every module resolvable in P resolves in the union to the same file (same real path, or
    same size and SHA-256) together with its companions (.olean.server, .olean.private, .ir).
Modules that differ or are missing are LISTED (exit code stays 0 for them): the gate must then prove that none of them
is in the import closure of that predecessor's roots (`mkgate.py --not-imported-by`). Exit 1 on a violation of 1-3."""
import datetime, hashlib, json, os, pathlib, sys

COMP = ('.olean', '.olean.server', '.olean.private', '.ir')
union_json, start_iso, scope_root = sys.argv[1:4]
preds = sys.argv[4:]
start = datetime.datetime.strptime(start_iso, '%Y-%m-%dT%H:%M:%SZ').replace(tzinfo=datetime.timezone.utc).timestamp()
scope_root = os.path.realpath(scope_root)
lp = lambda j: [p for p in json.load(open(j))['LEAN_PATH'].split(':') if p]

_top = {}
def top(entry):
    """top-level package names an entry provides: name -> True"""
    if entry not in _top:
        d = {}
        try:
            for c in os.scandir(entry):
                if c.name.endswith('.olean') and c.is_file(): d[c.name[:-6]] = True
                elif c.is_dir(): d[c.name] = True
        except OSError: pass
        _top[entry] = d
    return _top[entry]

_mods = {}
def modules(entry):
    """all module names with an .olean under an entry (symbolic links followed)"""
    if entry not in _mods:
        out = set(); seen = set()
        for root, dirs, files in os.walk(entry, followlinks=True):
            rp = os.path.realpath(root)
            if rp in seen or root[len(entry):].count(os.sep) > 14: dirs[:] = []; continue
            seen.add(rp)
            rel = os.path.relpath(root, entry)
            pre = '' if rel == '.' else rel.replace(os.sep, '.') + '.'
            for f in files:
                if f.endswith('.olean'): out.add(pre + f[:-6])
        _mods[entry] = out
    return _mods[entry]

def roots(path):
    r = {}
    for e in path:
        for k in top(e): r.setdefault(k, e)
    return r

def resolve(rt, m):
    e = rt.get(m.split('.')[0])
    if e is None: return None
    p = os.path.join(e, *m.split('.')) + '.olean'
    return p[:-6] if os.path.exists(p) else None   # stem without extension

_h = {}
def sha(p):
    rp = os.path.realpath(p)
    if rp not in _h:
        h = hashlib.sha256()
        with open(rp, 'rb') as f:
            for b in iter(lambda: f.read(1 << 22), b''): h.update(b)
        _h[rp] = h.hexdigest()
    return _h[rp]

def same(a, b):
    """compare two module stems: every companion present on one side must be present and identical on the other"""
    hashed = False
    for ext in COMP:
        pa, pb = a + ext, b + ext
        ea, eb = os.path.exists(pa), os.path.exists(pb)
        if ea != eb:
            # .ir is compiler IR of the same build (no kernel content): reported, but as a note
            return (f'NOTE (no kernel content): companion {ext} present on one side only' if ext == '.ir' else f'companion {ext} present on one side only'), hashed
        if not ea: continue
        if os.path.realpath(pa) == os.path.realpath(pb): continue
        if os.path.getsize(pa) != os.path.getsize(pb): return f'{ext} sizes differ', hashed
        hashed = True
        if sha(pa) != sha(pb): return f'{ext} SHA-256 differs', hashed
    return None, hashed

U = lp(union_json); RU = roots(U)
bad = []
pred_entries = set()
for j in preds: pred_entries |= set(lp(j))
own = [e for e in U if os.path.realpath(e).startswith(scope_root + os.sep)]
foreign = [e for e in U if e not in pred_entries and e not in own]
print(f'UNION {union_json}: {len(U)} entries; inside the worker scope: {len(own)}; of no predecessor and outside the scope: {len(foreign)}')
for e in foreign: bad.append('entry of no predecessor: ' + e)
for e in own:
    if os.path.basename(e.rstrip('/')) == 'objects':
        print(f'  worker objects {e}: modules {sorted(modules(e))}'); continue
    n = links = 0
    for root, dirs, files in os.walk(e, followlinks=False):
        for name in files + [d for d in dirs if os.path.islink(os.path.join(root, d))]:
            p = os.path.join(root, name); n += 1
            if not os.path.islink(p): bad.append('regular file in a worker union directory: ' + p); continue
            links += 1
            t = os.path.realpath(p)
            if not os.path.exists(t): bad.append('dangling link: ' + p)
            elif t.startswith(scope_root + os.sep): bad.append('link target inside the worker scope: ' + p)
    print(f'  worker union directory {e}: {n} entries, {links} symbolic links')

allU = set()
for e in U: allU |= modules(e)
late = []; resolved = 0
for m in sorted(allU):
    s = resolve(RU, m)
    if s is None: continue
    resolved += 1
    for ext in COMP:
        p = s + ext
        if os.path.exists(p):
            t = os.path.realpath(p)
            if os.stat(t).st_mtime >= start and not any(t.startswith(os.path.realpath(e) + os.sep) for e in own if os.path.basename(e.rstrip('/')) == 'objects'):
                late.append(t)
print(f'UNION resolves {resolved} modules; object files modified after {start_iso} outside the worker objects: {len(late)}')
for t in late[:10]: bad.append('modified after the session start: ' + t)

for j in preds:
    P = lp(j); RP = roots(P)
    mods = set()
    for e in P: mods |= modules(e)
    n = samepath = hashed_eq = 0; diff = []; missing = []
    for m in sorted(mods):
        a = resolve(RP, m)
        if a is None: continue
        n += 1
        b = resolve(RU, m)
        if b is None: missing.append(m); continue
        why, hashed = same(a, b)
        if why: diff.append((m, why, a, b))
        elif hashed: hashed_eq += 1
        else: samepath += 1
    print(f'PREDECESSOR {j}\n  resolvable modules {n}: same file {samepath}, same bytes by SHA-256 {hashed_eq}, DIFFERENT {len(diff)}, MISSING in the union {len(missing)}')
    for m, why, a, b in diff[:40]: print(f'  DIFFERENT {m}: {why}\n     predecessor {a}.olean\n     union       {b}.olean')
    for m in missing[:40]: print(f'  MISSING {m}')
print('VIOLATIONS:', len(bad))
for b in bad[:30]: print('  ' + b)
sys.exit(1 if bad else 0)
