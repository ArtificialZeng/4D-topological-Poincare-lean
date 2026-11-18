"""Bind original suppliers, reference source and successful local Lean objects."""
import hashlib
import json
from pathlib import Path
import subprocess

root = Path(__file__).resolve().parents[1]
config_file = root / "environment/environment.json"
config = json.loads(config_file.read_text())
dg = Path(config["reference_source_root"])
repo = root.parents[2]
search = [Path(p) for p in config["LEAN_PATH"].split(":")]

def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()

def obj(module):
    rel = Path(*module.split(".")).with_suffix(".olean")
    prefix = next((p for p in search if (p / rel.parts[0]).exists()
                   or (p / rel).exists()), None)
    path = prefix / rel if prefix else None
    return path if path and path.is_file() else None

def verify(module, source, receipt):
    data = json.loads(receipt.read_text())
    out = obj(module)
    assert data["exit_code"] == 0 and data["guard"] is None, receipt
    assert data["source_sha256"] == data["source_sha256_after"] == sha(source), source
    assert out and data["olean_sha256"] == sha(out), module
    return dict(source=str(source), source_sha256=sha(source), receipt=str(receipt),
                receipt_sha256=sha(receipt), object=str(out.resolve()), object_sha256=sha(out))

def git_blob(cwd, revision, path):
    return subprocess.check_output(["git", "-C", str(cwd), "show", f"{revision}:{path}"])

def assert_revision(cwd, revision, path):
    assert (cwd / path).read_bytes() == git_blob(cwd, revision, path), path

data = {"toolchain": {"path": config["lean"], "sha256": sha(config["lean"])},
        "environment_sha256": sha(config_file), "original": {}, "reference": {}, "local": {}}
for scope, name, revision in [
    ("lead_casson_actual_whitehead_outer_peripheral", "ActualWhiteheadOuterGroup", "a21897a3c5"),
    ("lead_casson_actual_unary_outer_group", "ActualUnaryOuterGroup", "368c213648"),
    ("lead_casson_actual_whitehead_exterior_cover", "ActualWhiteheadExteriorCoverDomain", "c9aa4d6c477ffb295badaea5fab614645c44d0e7"),
    ("lead_casson_actual_whitehead_lifted_longitude", "ActualWhiteheadPrototypeExterior", "c9aa4d6c477ffb295badaea5fab614645c44d0e7"),
]:
    packet = Path("research/git_codex") / scope
    src = packet / "source" / (name + ".lean")
    receipt = packet / "build" / (name + "-001.json")
    assert_revision(repo, revision, src)
    assert_revision(repo, revision, receipt)
    data["original"][name] = dict(revision=revision, **verify(name, repo / src, repo / receipt))
for receipt in sorted((root / "build/reference").glob("*.json")):
    name = receipt.stem.rsplit("-", 1)[0]
    run = json.loads(receipt.read_text())
    src = Path(run["command"][-3])
    assert run["source_sha256"] == sha(src), src
    if src.is_relative_to(dg) and name.startswith("DifferentialGeometry."):
        assert_revision(dg, "fd2f07fba4c6c102ba626c59153ad98da8f0d442", src.relative_to(dg))
    data["reference"][name] = (verify(name, src, receipt) if run["exit_code"] == 0 else
        dict(source=str(src), source_sha256=sha(src), receipt=str(receipt),
             receipt_sha256=sha(receipt), exit_code=run["exit_code"], resolved_object=None))
chain = dg / "DifferentialGeometry/Topology/PiecewiseLinear/MoiseChain.lean"
assert_revision(dg, "fd2f07fba4c6c102ba626c59153ad98da8f0d442", chain.relative_to(dg))
text = chain.read_text()
assert "∃ x : X, γ.Homotopic (ContinuousMap.const _ x)" in text
original = text.split("def Moise252 : Prop :=", 1)[1].split("open Classical in", 1)[0]
local = (root / "source/WhiteheadBoundaryPL.lean").read_text()
local = local.split("def BoundaryLoop252 : Prop :=", 1)[1].split("/--", 1)[0]
original = original.replace(
    """IsNullHomotopic ((⟨Set.inclusion hsub, continuous_inclusion hsub⟩ :
        C((connectedComponentComplex (boundaryComplex 3 K) c).space, K.space)).comp γ)""",
    """(∃ x : K.space, ((⟨Set.inclusion hsub, continuous_inclusion hsub⟩ :
        C((connectedComponentComplex (boundaryComplex 3 K) c).space, K.space)).comp γ).Homotopic
          (ContinuousMap.const _ x))""",
).replace("¬ IsNullHomotopic γ", "¬ (∃ x, γ.Homotopic (ContinuousMap.const _ x))")
assert original.split() == local.split(), "Local boundary contract has drifted"
data["reference"]["Moise252 contract"] = dict(
    source=str(chain), source_sha256=sha(chain), premise_match_after_inlining=True,
)

for src in sorted((root / "source").glob("*.lean")):
    runs = [r for r in sorted((root / "build").glob(src.stem + "-*.json"))
            if json.loads(r.read_text())["exit_code"] == 0]
    assert runs, src
    data["local"][src.stem] = verify(src.stem, src, runs[-1])
(root / "environment/source-bindings.json").write_text(json.dumps(data, indent=2) + "\n")
