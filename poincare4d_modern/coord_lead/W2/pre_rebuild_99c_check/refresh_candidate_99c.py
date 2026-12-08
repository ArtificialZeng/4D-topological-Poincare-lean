#!/usr/bin/env python3
"""Refresh CANDIDATE_99C_BUILD_ORDER.txt, CANDIDATE_99C_MANIFEST.txt, and DELTA order
for the final Frontier_Swarm_V15 + SwFinal_99C_Closer4D transitive source closure.

Strictly read-only on ROOT_BUILD_ORDER.txt, ROOT_CLOSURE_MANIFEST.txt, coord_lead/root_rebuild_out/,
and all 7 permanently frozen Lean files.
"""
from __future__ import annotations
import hashlib
import heapq
import os
import re
import sys
import time
from collections import Counter, deque
from pathlib import Path

REPO = Path("/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/poincare4d_modern")
PKGS_DIR = REPO.parent / "stable435/formal/.lake/packages"
RRO = REPO / "coord_lead/root_rebuild_out"
W2 = REPO / "coord_lead/W2"
PRE_DIR = W2 / "pre_rebuild_99c_check"
OUT_DIR = PRE_DIR / "out"
ROOT_MANIFEST = W2 / "ROOT_CLOSURE_MANIFEST.txt"

DEFAULT_ROOTS = [
    "Poincare4DModern.Final.Frontier_Swarm_V15",
    "Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_99C_Closer4D",
]

IMPORT_RE = re.compile(r"^\s*(?:public\s+|private\s+)?import\s+(?:all\s+)?([A-Za-z0-9_.']+)")
BLOCK_RE = re.compile(r"/-.*?-/", re.S)
LINE_RE = re.compile(r"--[^\n]*")
STR_RE = re.compile(r'"(?:\\.|[^"\\])*"')
TOK_RE = re.compile(r"(?<!\w)(?:sorry|admit|axiom|opaque)(?!\w)")


def sha256(p: Path) -> str:
    return hashlib.sha256(p.read_bytes()).hexdigest()


def main() -> int:
    roots = sys.argv[1:] if len(sys.argv) > 1 else DEFAULT_ROOTS
    ext_roots = {"Init", "Lean", "Std", "Lake"}
    if PKGS_DIR.is_dir():
        for pkg in PKGS_DIR.iterdir():
            lib = pkg / ".lake/build/lib/lean"
            if lib.is_dir():
                for child in lib.iterdir():
                    if child.is_dir() or child.suffix == ".olean":
                        ext_roots.add(child.stem)

    src_roots = [REPO, REPO / "vendor/oai_smooth_sphere", REPO / "vendor/layer_a2"]
    res_cache: dict[str, str | None] = {}

    def resolve_mod(mod: str) -> str | None:
        if mod in res_cache:
            return res_cache[mod]
        rel = Path(*mod.split(".")).with_suffix(".lean")
        for sr in src_roots:
            p = sr / rel
            if p.is_file():
                res_cache[mod] = str(p.relative_to(REPO))
                return res_cache[mod]
        res_cache[mod] = None if mod.split(".")[0] in ext_roots else "MISSING"
        return res_cache[mod]

    def parse_imports(rel: str) -> list[str]:
        deps: list[str] = []
        in_block = False
        for line in (REPO / rel).read_text(encoding="utf-8", errors="replace").splitlines():
            s = line.strip()
            if in_block:
                if "-/" in s:
                    in_block = False
                continue
            if s.startswith("/-"):
                if "-/" not in s:
                    in_block = True
                continue
            if s.startswith("--"):
                continue
            m = IMPORT_RE.match(line)
            if m:
                deps.append(m.group(1))
        return deps

    vis: dict[str, str] = {}
    missing: list[str] = []
    deps_map: dict[str, list[str]] = {}
    q = deque(roots)
    while q:
        m = q.popleft()
        if m in vis or m in missing:
            continue
        r = resolve_mod(m)
        if r is None:
            continue
        if r == "MISSING":
            missing.append(m)
            continue
        vis[m] = r
        ld = []
        for d in parse_imports(r):
            dr = resolve_mod(d)
            if dr is not None:
                ld.append(d)
                if d not in vis and d not in missing:
                    q.append(d)
        deps_map[m] = ld

    if missing:
        print(f"ERROR: missing_sources={len(missing)} {missing[:10]}", file=sys.stderr)
        return 1

    def has_rro_olean(mod: str) -> bool:
        p = RRO.joinpath(*mod.split(".")).with_suffix(".olean")
        return p.is_file() and p.stat().st_size > 0

    def sort_key(m: str):
        rp = vis[m]
        if rp.startswith("vendor/layer_a2/"):
            b = 0
        elif rp.startswith("vendor/oai_smooth_sphere/"):
            b = 1
        elif has_rro_olean(m):
            b = 2
        else:
            b = 3
        return (b, m)

    indeg = {m: 0 for m in vis}
    rdeps = {m: [] for m in vis}
    for m, ds in deps_map.items():
        for d in set(ds):
            if d in vis:
                indeg[m] += 1
                rdeps[d].append(m)

    heap = [sort_key(m) + (m,) for m, deg in indeg.items() if deg == 0]
    heapq.heapify(heap)
    topo: list[str] = []
    while heap:
        _, _, u = heapq.heappop(heap)
        topo.append(u)
        for v in rdeps[u]:
            indeg[v] -= 1
            if indeg[v] == 0:
                heapq.heappush(heap, sort_key(v) + (v,))

    if len(topo) != len(vis):
        print(f"ERROR: cycle detected topo={len(topo)} vis={len(vis)}", file=sys.stderr)
        return 1

    # Banned-token scan
    ban_hits = []
    for m in topo:
        txt = (REPO / vis[m]).read_text(encoding="utf-8", errors="replace")
        c = txt
        for _ in range(3):
            c = BLOCK_RE.sub("", c)
        c = LINE_RE.sub("", c)
        c = STR_RE.sub('""', c)
        if TOK_RE.search(c):
            hits = [ln.strip()[:100] for ln in c.splitlines() if "#print axioms" not in ln and TOK_RE.search(ln)]
            if hits:
                ban_hits.append((m, hits[:2]))

    # Check ROOT_CLOSURE_MANIFEST SHA drift on cached RRO modules
    root_shas = {}
    if ROOT_MANIFEST.is_file():
        for line in ROOT_MANIFEST.read_text(encoding="utf-8", errors="replace").splitlines():
            if line.startswith("#") or not line.strip():
                continue
            parts = line.split("\t")
            if len(parts) >= 3:
                root_shas[parts[0]] = parts[2]

    in_rro = [m for m in topo if has_rro_olean(m)]
    delta = [m for m in topo if not has_rro_olean(m)]
    rro_drift = [m for m in in_rro if m in root_shas and sha256(REPO / vis[m]) != root_shas[m]]

    # Check freshness & DAG timestamp monotonicity in pre_rebuild_99c_check/out/
    missing_out = []
    stale_out = []
    dag_stale = []
    real_in_out = 0
    symlink_in_out = 0
    for m in topo:
        op = OUT_DIR.joinpath(*m.split(".")).with_suffix(".olean")
        if not op.is_file() or op.stat().st_size == 0:
            missing_out.append(m)
            continue
        m_mtime = op.stat().st_mtime
        if m_mtime < (REPO / vis[m]).stat().st_mtime:
            stale_out.append(m)
        if op.is_symlink():
            symlink_in_out += 1
        else:
            real_in_out += 1
            for d in deps_map.get(m, []):
                if d not in vis:
                    continue
                dp = OUT_DIR.joinpath(*d.split(".")).with_suffix(".olean")
                if dp.is_file() and m_mtime < dp.stat().st_mtime:
                    dag_stale.append((m, d, round(dp.stat().st_mtime - m_mtime, 3)))

    def pkg_bucket(rp: str) -> str:
        if rp.startswith("vendor/layer_a2/"):
            return "IMMUTABLE_LAYER_A2"
        if rp.startswith("vendor/oai_smooth_sphere/"):
            return "IMMUTABLE_OAI"
        return "POINCARE4D_MODERN"

    order_path = W2 / "CANDIDATE_99C_BUILD_ORDER.txt"
    delta_path = PRE_DIR / "CANDIDATE_99C_DELTA_ORDER.txt"
    manifest_path = W2 / "CANDIDATE_99C_MANIFEST.txt"

    order_path.write_text("".join(f"{m}\t{vis[m]}\n" for m in topo), encoding="utf-8")
    delta_path.write_text("".join(f"{m}\t{vis[m]}\n" for m in delta), encoding="utf-8")

    ts = time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())
    hdr = [
        "# CANDIDATE_99C_MANIFEST.txt — Full Transitive Source Closure of Frontier_Swarm_V15 + SwFinal_99C_Closer4D",
        f"# Authority: CLAUDE-CMD-57 (#776 Front 2 D4) | Generated: {ts}",
        f"# Roots: {', '.join(roots)}",
        f"# Total non-Mathlib modules: {len(topo)} (Poincare4DModern={sum(1 for m in topo if vis[m].startswith('Poincare4DModern/'))}, OAI={sum(1 for m in topo if vis[m].startswith('vendor/oai_smooth_sphere/'))}, layer_a2={sum(1 for m in topo if vis[m].startswith('vendor/layer_a2/'))})",
        f"# Clean-room cache status: IN_ROOT_REBUILD_OUT={len(in_rro)} (read-only, sha_drift={len(rro_drift)}), DELTA_TO_BUILD={len(delta)}",
        f"# Clean-room out/ status: symlink_in_out={symlink_in_out}, real_in_out={real_in_out}, missing_in_out={len(missing_out)}, SRC_STALE={len(stale_out)}, DAG_STALE={len(dag_stale)}",
        f"# Verification: missing_sources=0, cycles=0, banned_token_hits={len(ban_hits)}",
        "# Format per line: <module_name>\\t<relative_source_path>\\t<sha256>\\t<cache_and_bucket_tag>",
        "",
    ]
    rows = []
    for m in topo:
        rp = vis[m]
        h = sha256(REPO / rp)
        tag = f"{'CACHED_ROOT_REBUILD_OUT' if has_rro_olean(m) else 'DELTA_99C'}|{pkg_bucket(rp)}"
        rows.append(f"{m}\t{rp}\t{h}\t{tag}")
    manifest_path.write_text("\n".join(hdr + rows) + "\n", encoding="utf-8")

    print(f"TOTAL={len(topo)} MISSING_SRC=0 CYCLES=0 BANNED={len(ban_hits)} RRO={len(in_rro)} RRO_DRIFT={len(rro_drift)} DELTA={len(delta)}")
    print(f"OUT_STATUS: symlink_in_out={symlink_in_out} real_in_out={real_in_out} missing_in_out={len(missing_out)} SRC_STALE={len(stale_out)} DAG_STALE={len(dag_stale)}")
    if missing_out:
        print("  missing_in_out sample:", missing_out[:10])
    if stale_out:
        print("  SRC_STALE sample:", stale_out[:10])
    if dag_stale:
        print("  DAG_STALE sample:", dag_stale[:10])
    if ban_hits:
        print("  ban_hits:", ban_hits[:10])
    for p in (order_path, manifest_path, delta_path):
        print(f"SHA {p.name}: {sha256(p)} ({p.stat().st_size} B)")
    return 0 if not ban_hits and not rro_drift else 2


if __name__ == "__main__":
    raise SystemExit(main())
