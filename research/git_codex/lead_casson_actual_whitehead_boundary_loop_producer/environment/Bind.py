"""Verify source/receipt bindings and report cached reference objects."""
from Build import *
import sys

def assert_git_content(worktree, revision, path):
    rel = path.relative_to(worktree)
    assert path.read_bytes() == git(worktree, "show", f"{revision}:{rel.as_posix()}"), path

def verify_run(module, source, obj, receipt):
    data = json.loads(receipt.read_text())
    assert data["exit_code"] == 0 and data["guard"] is None, receipt
    assert data["source_sha256"] == data.get("source_sha256_after", data["source_sha256"]) == digest(source), source
    assert data["object_sha256" if "object_sha256" in data else "olean_sha256"] == digest(obj), obj
    return dict(source=str(source), source_sha256=digest(source), object=str(obj),
                object_sha256=digest(obj), receipt=str(receipt), receipt_sha256=digest(receipt))

def bind():
    graph = json.loads((BUILD / "graph.json").read_text())
    repo = ROOT.parents[2]
    previous = json.loads((PRIOR / "environment/source-bindings.json").read_text())
    bindings = dict(toolchain=str(LEAN), toolchain_sha256=digest(LEAN),
                    reference=REFERENCE_PIN, accepted_consumer=INTEGRATION_PIN,
                    prior={}, locally_built={}, lake_traced={}, unresolved={})
    for name in ("WhiteheadBoundaryPL", "WhiteheadOuterCompression"):
        record = previous["local"][name]
        src, obj, rec = (Path(record[k]) for k in ("source", "object", "receipt"))
        assert_git_content(repo, INTEGRATION_PIN, src)
        assert_git_content(repo, INTEGRATION_PIN, rec)
        bindings["prior"][name] = verify_run(name, src, obj, rec)
    trace_pairs = []
    for name, node in graph["nodes"].items():
        if "source" not in node:
            continue
        patch = REPAIRS / relative(name, ".lean")
        src = patch if patch.is_file() else Path(node["source"])
        obj = artifact(name, [*PATHS, CORE])
        if not obj:
            bindings["unresolved"][name] = str(src)
            continue
        obj = obj.resolve()
        if obj.is_relative_to(OVERLAY):
            runs = sorted((BUILD / "runs" / name).glob("*.json"))
            bindings["locally_built"][name] = verify_run(name, src, obj, runs[-1])
            continue
        if name in previous["reference"] and "object" in previous["reference"][name]:
            old = previous["reference"][name]
            bindings["prior"][name] = verify_run(name, src, obj, Path(old["receipt"]))
            continue
        trace = obj.with_suffix(".trace")
        if not name.startswith("DifferentialGeometry.") or not trace.is_file():
            continue
        info = json.loads(trace.read_text())
        bits = info["outputs"]["o"]
        objhash = bits[0].split(".")[0] if isinstance(bits, list) else bits.split(".")[0]
        candidates = [x for x in info.get("inputs", [])
                      if isinstance(x, list) and len(x) == 2 and x[0] == str(src)]
        if len(candidates) != 1:
            raise RuntimeError(f"Cache trace has no unique input source for {name}")
        srchash = candidates[0][1]
        trace_pairs.append("\t".join((name, str(src), srchash, str(obj), objhash)))
        bindings["lake_traced"][name] = dict(source=str(src), source_sha256=digest(src),
                                            object=str(obj), object_sha256=digest(obj),
                                            trace=str(trace), trace_sha256=digest(trace))
    (BUILD / "cache-pairs.tsv").write_text("\n".join(trace_pairs) + "\n")
    write_json(BUILD / "source-bindings.json", bindings)
    print(f"Lake content pairs={len(trace_pairs)} prior={len(bindings['prior'])} local={len(bindings['locally_built'])}")
    return bindings

if __name__ == "__main__":
    bindings = bind()
    if "--verify-cache" in sys.argv:
        raise SystemExit(run("CacheProof", ROOT / "environment", ROOT / "environment/CacheProof.lean"))
