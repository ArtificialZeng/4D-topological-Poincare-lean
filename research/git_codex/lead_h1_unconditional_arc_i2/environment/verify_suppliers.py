"""Pin the original scoped import objects and verify every overlap before Lean."""
import collections
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess

root = Path(__file__).resolve().parents[1]
worktrees = root.parents[3]
integration = worktrees / "integration"
connector = root.parent / "lead_h1_arc_actual_connector"
assembly = Path("/Users/zeng/Lean4D-worktrees/codex-arc-assembly/research/git_codex/lead_h1_arc_final_assembly")
i2 = Path("/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_h1_i2_geometry")
endpoint = root.parent / "lead_h1_arc_endpoint_preparation"
arc = root.parent / "lead_h1_arc_site"
hnf = i2.parent / "lead_h1_hnf_coordinates"
handle = worktrees / "claude-q/research/git_claude/lead_h1_handle_leaf"

def sha(p):
    digest = hashlib.sha256()
    with p.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            digest.update(chunk)
    return digest.hexdigest()

def cfg(scope):
    return json.loads((scope / "environment/environment.json").read_text())

def paths(scope):
    return [Path(p).resolve() for p in cfg(scope)["LEAN_PATH"].split(":")]

roots = list(dict.fromkeys(p for scope in [connector, assembly, i2] for p in paths(scope)))
assert len({cfg(p)["lean"] for p in [connector, assembly, i2, endpoint, hnf]}) == 1

artifacts = collections.defaultdict(list)
for p in roots:
    assert p.is_dir(), p
    for d, _, fs in os.walk(p, followlinks=True):
        for name in fs:
            if ".olean" in name or name.endswith(".ir"):
                f = Path(d) / name
                artifacts[str(f.relative_to(p))].append(f)
overlaps = {}
for name, providers in sorted(artifacts.items()):
    if len(providers) > 1:
        hashes = {sha(p) for p in providers}
        assert len(hashes) == 1, (name, providers)
        overlaps[name] = {"sha256": hashes.pop(), "providers": list(map(str, providers))}

pins = {}
def integrated(path, commit):
    rel = str(path.relative_to(path.parents[4]))
    return subprocess.run(
        ["git", "-C", str(integration), "show", f"{commit}:{rel}"],
        stdout=subprocess.PIPE, check=True
    ).stdout

def pin(scope, module, commit=None):
    source = scope / "source" / f"{module}.lean"
    obj = scope / "objects" / f"{module}.olean"
    providers = artifacts[f"{module}.olean"]
    assert providers and obj in providers and sha(providers[0]) == sha(obj), module
    chosen = None
    for receipt in sorted((scope / "build").glob(f"{module}-*.json"), reverse=True):
        data = json.loads(receipt.read_text())
        if (data["exit_code"] == 0 and data.get("olean_sha256") == sha(obj)
                and data.get("source_sha256") == sha(source)):
            chosen = receipt
            break
    assert chosen is not None, module
    snap = chosen.with_suffix(".source.lean.txt")
    log = chosen.with_suffix(".log")
    assert sha(snap) == sha(source) == data["source_sha256_after"], module
    assert sha(log) == data["log_sha256"] and not data.get("watchdog_kill") and not data.get("guard"), module
    if commit:
        for p in (source, snap, chosen):
            assert integrated(p, commit) == p.read_bytes(), p
    pins[module] = {
        "source": str(source), "snapshot": str(snap), "source_sha256": sha(source),
        "object": str(obj), "object_sha256": sha(obj), "selected_object": str(providers[0]),
        "receipt": str(chosen), "receipt_sha256": sha(chosen), "log_sha256": sha(log),
        "supplier_environment_sha256": data.get("environment_sha256"),
        "integrated_at": commit,
        "direct_source_imports": re.findall(r"^import (\S+)", source.read_text(), re.M)
    }

for scope, commit, modules in [
    (connector, "d94879318be4af7db0602d5c13e158c60aac6a23",
     ["ARCActualConnector", "ARCActualConnectorAudit1118", "ARCActualConnectorAvoid",
      "ARCActualConnectorAxial", "ARCActualConnectorHeight", "ARCActualConnectorParameter"]),
    (assembly, "a2a979ed8ec976dedb37c25bca9e0d4e60cf3641",
     ["ARCAssembly", "ARCAssemblyAudit", "ARCAssemblyJoin", "ARCAssemblyParameter", "ARCAssemblyTarget"]),
    (endpoint, "af2242a4d2e2e391c806eaef1ed84798e9379aa5",
     ["ARCEndpointPreparation", "ARCEndpointMovedSeed", "ARCEndpointTraces",
      "ARCEndpointGerms", "ARCEndpointGermMatch", "ARCEndpointAudit1118"]),
    (i2, "5c134eac9b3105593f39876a34a8e4edf3cfa11f",
     ["H1I2Nov18Main", "H1I2Nov18Gap", "H1I2Nov18Select", "H1I2Nov18Subpath",
      "H1I2Nov18Local", "H1I2Nov18Cut", "H1I2Nov18Batch", "H1I2Nov18Transverse",
      "H1I2Nov18FreshFeet", "H1I2Nov18GapDisjoint", "H1I2Nov18DisjointCuts",
      "H1I2Nov18SmoothReduce", "H1I2Nov18SideEmbedding", "H1I2Nov18FinalizeAudit"]),
    (hnf, "1cca3d4883e41301dd4d890642d01b614a230ac2", ["HNFCFinal", "HNFCAudit"]),
    (i2, None, ["H1I2Statements", "H1I2Reduction"]),
    (arc, None, ["ARCTransportStatements", "ARCTransportGlue"]),
    (handle, None, ["H1HandleTarget", "H1HandleTargetR2", "H1HandleReduceR2"])
]:
    for module in modules:
        pin(scope, module, commit)

# Verify the assembly supplier's exact recorded choice of shared objects.
for item in json.loads((assembly / "environment/dependencies.json").read_text()):
    n = item["module"]
    assert sha(Path(item["olean"])) == item["olean_sha256"] == sha(artifacts[f"{n}.olean"][0]), n
    if n in pins:
        assert item["source_sha256"] == pins[n]["source_sha256"], n
        assert item["receipt_sha256"] == pins[n]["receipt_sha256"], n
assert pins["ARCTransportStatements"]["source_sha256"] == (arc / "ARC_TRANSPORT_FREEZE.sha256").read_text().split()[0]
assert pins["ARCActualConnector"]["direct_source_imports"] == ["ARCActualConnectorAvoid", "ARCActualConnectorParameter"]
assert pins["ARCAssembly"]["direct_source_imports"] == ["ARCAssemblyJoin", "H1I2Nov18Main"]
assert pins["ARCAssemblyTarget"]["direct_source_imports"] == ["ARCTransportGlue", "ARCEndpointPreparation"]

config = cfg(assembly)
config["LEAN_PATH"] = ":".join(map(str, [root / "objects", *roots]))
assert (config["max_seconds"], config["max_rss_bytes"], config["max_heartbeats"],
        config["max_official_attempts"]) == (240, 8 << 30, 8_000_000, 3)
for name, content in [
    ("environment.json", config),
    ("supplier_pins.json", {"lean": config["lean"], "root_count": len(roots),
      "artifact_count": len(artifacts), "overlaps": overlaps, "pins": pins})
]:
    path = root / "environment" / name
    rendered = json.dumps(content, indent=2) + "\n"
    if path.exists() and path.read_text() != rendered:
        assert name == "supplier_pins.json", path
        previous = json.loads(path.read_text())
        for key in previous.keys() - {"pins"}:
            assert previous[key] == content[key], key
        for key, pin_data in previous["pins"].items():
            assert content["pins"][key] == pin_data, key
        path.write_text(rendered)
    elif not path.exists():
        path.write_text(rendered)
print(f"Verified {len(pins)} exact supplier receipts and {len(overlaps)} overlaps across {len(roots)} roots")
