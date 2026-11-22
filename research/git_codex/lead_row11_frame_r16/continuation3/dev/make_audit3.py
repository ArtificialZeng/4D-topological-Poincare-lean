from pathlib import Path


prior = Path("../continuation2/source/R11FAudit2.lean").read_text()
audit_infrastructure = prior[prior.index("import Lean"):prior.index("  let owners")]
owner_loop = prior[prior.index("  let known"):prior.index("  for (name, owner)")]
closure = prior[prior.index("  let mut pending"):].replace("CONTINUATION2", "CONTINUATION3")

roots = {
    "R11FAnnularGauge": "relativeGaugeExtension_iff_homotopic",
    "R11FChartPasting": "CompatibleCharts.paste",
    "R11FInteriorObstruction": "wallModel_no_chart_on_disk",
    "R11FKAscending": "canonicalX_middle_germs_of_regular_interior",
    "R11FLevelInterior": "interior_of_open_standard_chart",
    "R11FOpenComparison": "actualOpenComparison",
    "R11FProducer": "canonical_active_h5_of_relative_products",
    "R11FProductInterior": "RelativeProductAtlas.open_center_product",
    "R11FReferenceGauge": "ReferenceCornerGerm.reflectNormal",
    "R11FRegularSheetGerm": "singleSheetGerm_of_regularEmbedding",
    "R11FRelativeProduct": "markedProductFitOfAtlas",
    "R11FRepairedProbe": "repaired_h5_empty_of_odd_B_connecting",
    "R11FWindingGauge": "relativeGaugeExtension_iff_winding",
    "R11FXAscender": "canonicalX_open_germs_iff_middle",
}
modules = sorted(p.stem for p in Path("source").glob("R11F*.lean") if p.stem != "R11FAudit3")
missing = set(modules).difference(roots)
assert not missing, missing

guards = [
    "  for (name, owner) in #[",
    ",\n".join(f"    (`Poincare4D.R11F.{roots[m]},`{m})" for m in modules) + "] do",
    "    requireOwner env name owner",
    """  requireBodyDependency env `Poincare4D.R11F.canonical_h5_of_relative_products
    `Poincare4D.R11F.canonical_h5_of_leaves
  requireBodyDependency env `Poincare4D.R11F.markedProductFitOfAtlas
    `Poincare4D.R11F.RelativeProductAtlas.adapted
  requireBodyDependency env `Poincare4D.R11F.repaired_h5_empty_of_odd_B_connecting
    `Poincare4D.R11F.repaired_h5_empty_of_forward_trapped_plus""",
]

owners = [f"`{module}" for module in modules]
batches = [owners[start : start + 4] for start in range(0, len(owners), 4)]
owner_block = "  let owners : Array Name := #[" + ",\n    ".join(",".join(row) for row in batches) + "]\n"
source = ("".join(f"import {module}\n" for module in modules) + audit_infrastructure
          + owner_block + owner_loop + "\n".join(guards) + "\n" + closure)
Path("dev/probe/R11FAudit3.lean").write_text(source)
