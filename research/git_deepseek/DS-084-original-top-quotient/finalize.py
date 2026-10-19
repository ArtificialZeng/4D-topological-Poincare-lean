#!/usr/bin/env python3
"""Bind existing saved-source receipts; never run Lean, Git or receipt commands."""
from pathlib import Path
import argparse
import datetime as dt
import hashlib
import json
import re
import tempfile


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def bind(scope, repo, main, next_step, inherited):
    scope, repo = scope.resolve(), repo.resolve()
    scope.relative_to(repo)
    if not re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*", main):
        raise ValueError("main must be an owned module name without .lean")
    files = []
    for path in sorted(scope.rglob("*")):
        rel = path.relative_to(scope)
        if "objects" in rel.parts or "__pycache__" in rel.parts:
            continue
        if path.is_symlink():
            raise ValueError(f"refusing symlink: {rel}")
        if not path.is_file() or path.name == "READY_FOR_COMMIT.json":
            continue
        if re.search(r"(^\.env($|\.)|credential|secret|token|\.pem$|\.key$)", path.name, re.I):
            raise ValueError(f"refusing credential-like filename: {rel}")
        files.append(path)
    if len(files) > 64 or sum(p.stat().st_size for p in files) > 2 * 1024 * 1024:
        raise ValueError("manifest scope exceeds 64 files / 2 MiB; ask root for bounded recovery")
    sources = [p for p in files if p.suffix == ".lean"]
    if scope / (main + ".lean") not in sources or scope / "Audit.lean" not in sources:
        raise ValueError("saved owned main and Audit sources are required")
    checks = {}
    for source in sources:
        candidates = list((scope / "build").glob(source.stem + "-*.json"))
        if not candidates:
            raise ValueError(f"no receipt for {source.name}, including probes")
        receipt = max(candidates, key=lambda p: (p.stat().st_mtime_ns, p.name))
        data = json.loads(receipt.read_text())
        if data.get("exit_code") != 0 or data.get("source_sha256") != sha(source):
            raise ValueError(f"latest receipt failed or source changed: {source.name}")
        command = data.get("command", [])
        if not isinstance(command, list) or str(source) not in command:
            raise ValueError(f"receipt is not for this exact saved source: {source.name}")
        log = receipt.with_suffix(".txt")
        if not log.is_file():
            raise ValueError(f"trackable .txt log missing: {receipt.name}")
        text = log.read_text()
        if re.search(r"\b(?:warning|error):|\bsorryAx\b", text):
            raise ValueError(f"error/warning/unproved dependency in {log.name}")
        # This supplements, and does not replace, the actual owned Lean audit.
        for axioms in re.findall(r"depends on axioms:\s*\[([^]]*)\]", text, re.S):
            if set(re.findall(r"[A-Za-z_][A-Za-z0-9_.]*", axioms)) - {
                "propext", "Classical.choice", "Quot.sound"
            }:
                raise ValueError(f"nonstandard printed axiom in {log.name}")
        checks[source.stem] = {
            "command": command, "cwd": str(scope), "exit_code": 0,
            "source_sha256": sha(source), "receipt_path": str(receipt),
            "finished_at": dt.datetime.fromtimestamp(log.stat().st_mtime, dt.timezone.utc).isoformat(),
            "log_path": str(log), "log_sha256": sha(log), "warning_count": 0,
        }
    audit_log = Path(checks["Audit"]["log_path"]).read_text()
    if "depends on axioms:" not in audit_log and "AUDIT" not in audit_log:
        raise ValueError("Audit log contains no actual axiom evidence")
    result = {
        "source_files": {str(p.relative_to(repo)): sha(p) for p in sources},
        "files": [str(p.relative_to(repo)) for p in files],
        "build": dict(checks[main], inherited_commits=inherited),
        "checks": checks, "next_step": next_step,
        "metadata_note": "Bound from existing current receipts only; no command executed. Actual Lean owned audit and mathematical review remain distinct obligations.",
    }
    output = scope / "READY_FOR_COMMIT.json"
    output.write_text(json.dumps(result, indent=2) + "\n")
    return output


def self_test():
    with tempfile.TemporaryDirectory(prefix="ds083-finalize-fixture-") as tmp:
        repo = Path(tmp).resolve()
        scope = repo / "research/git_deepseek/fixture"
        (scope / "build").mkdir(parents=True)
        for module in ("Main", "Audit"):
            source = scope / (module + ".lean")
            source.write_text("-- isolated nonmathematical fixture only\n")
            log = scope / "build" / (module + "-001.txt")
            log.write_text("'fixture' depends on axioms: [propext, Classical.choice, Quot.sound]\n")
            log.with_suffix(".json").write_text(json.dumps({
                "command": ["fixture-no-execution", str(source)],
                "exit_code": 0, "source_sha256": sha(source),
            }))
        assert bind(scope, repo, "Main", "fixture", []).exists()
        source = scope / "Main.lean"
        old = source.read_bytes()
        source.write_bytes(old + b"-- changed\n")
        try:
            bind(scope, repo, "Main", "fixture", [])
        except ValueError:
            pass
        else:
            raise AssertionError("stale source accepted")
        source.write_bytes(old)
        (scope / "build/Audit-001.txt").write_text("warning: fixture\n")
        try:
            bind(scope, repo, "Main", "fixture", [])
        except ValueError:
            pass
        else:
            raise AssertionError("warning accepted")
    print("PASS: isolated valid / stale-source / warning fixtures; no Lean/model/Git")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--main")
    parser.add_argument("--next-step", default="Author compiled checkpoint; remaining obligations must be stated honestly.")
    parser.add_argument("--inherited", nargs="*", default=[])
    parser.add_argument("--self-test", action="store_true")
    args = parser.parse_args()
    if args.self_test:
        self_test()
    elif not args.main:
        parser.error("--main required, or use --self-test")
    else:
        owned = Path(__file__).resolve().parent
        print(bind(owned, owned.parents[2], args.main, args.next_step, args.inherited))
