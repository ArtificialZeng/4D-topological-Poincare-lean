#!/usr/bin/env python3
import hashlib
import json
import os
import re
from collections import Counter, deque
from pathlib import Path

ENV_PATH = Path(
    "/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/universe_actual_puncture_smoothing/environment.json"
)
env = json.loads(ENV_PATH.read_text())
LEAN_PATHS = [Path(p) for p in env["LEAN_PATH"].split(":") if p]

STD_ROOTS = {
    "Init",
    "Std",
    "Lean",
    "Lake",
    "Mathlib",
    "Batteries",
    "Qq",
    "Aesop",
    "ProofWidgets",
    "ImportGraph",
    "LeanSearchClient",
    "Plausible",
    "MathlibTest",
}

STABLE_FORMAL_CODEX_DESK = Path("/Users/zeng/Lean4D-worktrees/codex-desk/stable435/formal")
STABLE_FORMAL_BASE = Path(
    "/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/formal"
)
STABLE_DG_BASE = Path(
    "/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/differential-geometry"
)

# Explicit overrides where a higher-precedence LEAN_PATH dir (e.g. /tmp/ds26fix)
# shadowed a lower-precedence module of the same name.
EXPLICIT_OVERRIDES = {
    "Contract": Path(
        "/Users/zeng/Lean4D-worktrees/deepseek/research/git_deepseek/DS-026-top-cell-isotopy/Contract.lean"
    ),
}

# Verified source directories for collaboration/tmp-built modules
FALLBACK_FLAT_DIRS = [
    Path("/Users/zeng/Lean4D-worktrees/integration/research/git_codex/original_center_compression"),
    Path("/Users/zeng/Lean4D-worktrees/deepseek/research/git_deepseek/DS-027-formal-source-isotopy"),
    Path("/Users/zeng/Lean4D-worktrees/deepseek/research/git_deepseek/DS-026-top-cell-isotopy"),
    Path("/Users/zeng/Lean4D-worktrees/deepseek/research/git_deepseek/DS-025-top-cell-shell"),
    Path("/Users/zeng/Lean4D-worktrees/auto-codex-3/research/git_codex/generic_regular_factorization"),
    Path("/Users/zeng/Lean4D-worktrees/codex/research/git_codex/normalized_handle_extension"),
    Path("/Users/zeng/Lean4D-worktrees/codex/research/git_codex/formal_spatial_germs"),
]


def is_std_or_mathlib(mod: str) -> bool:
    return mod.split(".")[0] in STD_ROOTS


def mod_to_rel(mod: str, ext: str) -> Path:
    return Path(*mod.split(".")).with_suffix(ext)


def find_olean(mod: str):
    rel = mod_to_rel(mod, ".olean")
    for d in LEAN_PATHS:
        cand = d / rel
        if cand.exists():
            return cand, cand.resolve()
    return None, None


def parse_imports(lean_file: Path):
    text = lean_file.read_text(encoding="utf-8", errors="replace")
    imports = []
    in_block = 0
    for line in text.splitlines():
        s = line.strip()
        if in_block > 0:
            in_block += s.count("/-") - s.count("-/")
            continue
        if s.startswith("/-"):
            in_block += s.count("/-") - s.count("-/")
            continue
        if not s or s.startswith("--"):
            continue
        if s in ("module", "prelude"):
            continue
        m = re.match(
            r"^(?:public\s+|meta\s+)*import\s+(?:all\s+)?([A-Za-z0-9_.'\u0080-\uffff]+)",
            s,
        )
        if m:
            imports.append(m.group(1))
        else:
            break
    return imports


sha_cache = {}


def sha256_file(p: Path) -> str:
    if p not in sha_cache:
        sha_cache[p] = hashlib.sha256(p.read_bytes()).hexdigest()
    return sha_cache[p]


# Per-directory parsed JSON source maps: dir -> { stem -> [(path, expected_sha_or_None, json_name)] }
dir_json_index = {}


def index_dir_jsons(d: Path):
    if d in dir_json_index:
        return dir_json_index[d]
    mapping = {}
    if not d.exists() or not d.is_dir():
        dir_json_index[d] = mapping
        return mapping
    if d.name in (
        "git_codex",
        "git_deepseek",
        "research",
        "Lean4D-worktrees",
        "collaboration",
        "parallel_codex",
        "terminal_codex_wave_20261018",
    ):
        dir_json_index[d] = mapping
        return mapping
    lean_re = re.compile(r'(/[^"\'\s,\]\}]+/([A-Za-z0-9_]+)\.lean)')
    sha_re = re.compile(r'"([0-9a-f]{64})"')
    for jf in sorted(d.glob("*.json")):
        try:
            st = jf.stat()
            if st.st_size > 2_000_000:
                continue
            txt = jf.read_text(errors="replace")
        except Exception:
            continue
        for m in lean_re.finditer(txt):
            path_str, stem = m.group(1), m.group(2)
            # Check a small window after the match for a sha256
            window = txt[m.end() : m.end() + 400]
            sm = sha_re.search(window)
            exp_sha = sm.group(1) if sm else None
            mapping.setdefault(stem, []).append((path_str, exp_sha, jf.name))
    dir_json_index[d] = mapping
    return mapping


def search_json_for_source(mod: str, olean: Path):
    base_stem = mod.split(".")[-1]
    search_dirs = [
        olean.parent,
        olean.parent.parent,
        olean.parent.parent / "build",
        olean.parent.parent.parent,
    ]
    seen_dirs = set()
    sha_matches = []
    path_matches = []
    seen_paths = set()
    for d in search_dirs:
        if d in seen_dirs:
            continue
        seen_dirs.add(d)
        idx = index_dir_jsons(d)
        for path_str, exp_sha, jname in idx.get(base_stem, []):
            p = Path(path_str)
            if not p.exists():
                continue
            rp = p.resolve()
            if exp_sha and sha256_file(rp) == exp_sha:
                sha_matches.append((jname, rp))
            elif rp not in seen_paths:
                seen_paths.add(rp)
                path_matches.append((jname, rp))
    if sha_matches:
        return sha_matches[0][1], f"json_sha({sha_matches[0][0]})"
    if path_matches:
        return path_matches[0][1], f"json_path({path_matches[0][0]})"
    return None, None


def find_lean_for_olean(mod: str, olean: Path | None):
    if mod in EXPLICIT_OVERRIDES:
        return EXPLICIT_OVERRIDES[mod].resolve(), "explicit_override(ds26fix)"

    rel = mod_to_rel(mod, ".lean")

    # If the olean lives inside a compatibility/objects directory and the matching
    # compatibility shim .lean exists right beside it, use that exact shim!
    if olean is not None and "compatibility/objects/" in str(olean):
        compat_root = Path(str(olean).split("compatibility/objects/")[0]) / "compatibility"
        c = compat_root / rel
        if c.exists():
            return c.resolve(), "compat_shim"

    if mod.startswith(("Poincare4D.", "PoincareLib.")) or mod in ("Poincare4D", "PoincareLib"):
        for label, base in [
            ("stable435/formal(codex-desk)", STABLE_FORMAL_CODEX_DESK),
            ("stable435/formal(base)", STABLE_FORMAL_BASE),
        ]:
            c = base / rel
            if c.exists():
                return c.resolve(), label

    if mod.startswith("DifferentialGeometry.") or mod == "DifferentialGeometry":
        c = STABLE_DG_BASE / rel
        if c.exists():
            return c.resolve(), "stable435/dg"

    if olean is not None:
        # 1. Check JSON receipts with SHA match first
        jp, jhow = search_json_for_source(mod, olean)
        if jp is not None and jhow.startswith("json_sha"):
            return jp, jhow

        # 2. Walk up from olean.parent looking for rel
        cur = olean.parent
        for _ in range(5):
            c = cur / rel
            if c.exists():
                return c.resolve(), "local_tree"
            for sub in [
                "src",
                "lean",
                "development",
                "evidence",
                "compatibility",
                "source",
                "sources",
                "inputs",
                "compat",
                "formal",
            ]:
                c2 = cur / sub / rel
                if c2.exists():
                    return c2.resolve(), f"local_sub({sub})"
            if cur.name in (
                "git_codex",
                "git_deepseek",
                "research",
                "Lean4D-worktrees",
                "collaboration",
            ):
                break
            cur = cur.parent

        # 3. JSON path match without SHA
        if jp is not None:
            return jp, jhow

    # 4. Verified fallback flat directories
    for d in FALLBACK_FLAT_DIRS:
        c = d / rel
        if c.exists():
            return c.resolve(), f"fallback_dir({d.name})"

    return None, "missing"


def main():
    roots = {
        "UniverseActualPunctureSmoothing": Path(
            "/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/universe_actual_puncture_smoothing/UniverseActualPunctureSmoothing.lean"
        ),
        "Poincare4D.Freedman.Proper.ActualBareProductConsumer": Path(
            "/Users/zeng/Lean4D-worktrees/codex-desk/stable435/formal/Poincare4D/Freedman/Proper/ActualBareProductConsumer.lean"
        ),
    }

    visited = {}
    q = deque()

    for mod, lf in roots.items():
        ol_raw, ol_res = find_olean(mod)
        visited[mod] = {
            "module": mod,
            "lean": lf.resolve(),
            "olean_raw": ol_raw,
            "olean": ol_res,
            "how": "root",
            "imports": [],
        }
        q.append(mod)

    missing_olean = []
    missing_lean = []

    while q:
        mod = q.popleft()
        rec = visited[mod]
        lf = rec["lean"]
        if lf is None:
            continue
        imps = parse_imports(lf)
        rec["imports"] = [i for i in imps if not is_std_or_mathlib(i)]
        for imp in rec["imports"]:
            if imp in visited:
                continue
            ol_raw, ol_res = find_olean(imp)
            if ol_res is None:
                missing_olean.append((imp, mod))
            lf2, how = find_lean_for_olean(imp, ol_res)
            if lf2 is None:
                missing_lean.append((imp, str(ol_res), mod))
            visited[imp] = {
                "module": imp,
                "lean": lf2,
                "olean_raw": ol_raw,
                "olean": ol_res,
                "how": how,
                "imports": [],
            }
            q.append(imp)

    print(f"Total non-Mathlib modules: {len(visited)}")
    print(f"Missing .olean: {len(missing_olean)}")
    for x in missing_olean:
        print("  NO OLEAN:", x)
    print(f"Missing .lean: {len(missing_lean)}")
    for x in missing_lean:
        print("  NO LEAN:", x)

    by_top = Counter()
    lines_by_top = Counter()
    total_lines = 0
    for mod, rec in visited.items():
        top = mod.split(".")[0]
        if top not in ("DifferentialGeometry", "Poincare4D", "PoincareLib"):
            top = "<flat>"
        by_top[top] += 1
        if rec["lean"] is not None:
            n = len(rec["lean"].read_bytes().splitlines())
            lines_by_top[top] += n
            total_lines += n

    print("\nBreakdown:")
    for k in sorted(by_top):
        print(f"  {k:24s}: {by_top[k]:4d} files, {lines_by_top[k]:8d} lines")
    print(f"  {'TOTAL':24s}: {len(visited):4d} files, {total_lines:8d} lines")

    # Verify .ilean directImports consistency where .ilean exists!
    ilean_checked = 0
    ilean_mismatches = []
    for mod, rec in visited.items():
        ol = rec["olean"]
        if ol is None or rec["lean"] is None:
            continue
        ilean = ol.with_suffix(".ilean")
        if not ilean.exists():
            continue
        try:
            idata = json.loads(ilean.read_text())
        except Exception:
            continue
        ilean_checked += 1
        if "directImports" in idata:
            di = set(
                x[0] if isinstance(x, list) else x
                for x in idata["directImports"]
            )
            di_nonstd = {x for x in di if not is_std_or_mathlib(x)}
            src_nonstd = set(rec["imports"])
            if di_nonstd != src_nonstd:
                ilean_mismatches.append(
                    (
                        mod,
                        sorted(di_nonstd - src_nonstd),
                        sorted(src_nonstd - di_nonstd),
                        str(rec["lean"]),
                        str(ol),
                    )
                )

    print(f"\n.ilean checked: {ilean_checked}, import mismatches: {len(ilean_mismatches)}")
    for mm in ilean_mismatches[:30]:
        print("  MISMATCH:", mm)

    out = Path("coord_lead/W2/A9/closure.json")
    manifest = []
    for mod in sorted(visited):
        rec = visited[mod]
        lf = rec["lean"]
        manifest.append(
            {
                "module": mod,
                "lean": str(lf) if lf else None,
                "sha256": sha256_file(lf) if lf else None,
                "lines": len(lf.read_bytes().splitlines()) if lf else 0,
                "olean": str(rec["olean"]) if rec["olean"] else None,
                "how": rec["how"],
                "imports": rec["imports"],
            }
        )
    out.write_text(json.dumps(manifest, indent=2) + "\n")
    print(f"\nWrote {out} ({len(manifest)} entries)")


if __name__ == "__main__":
    main()
