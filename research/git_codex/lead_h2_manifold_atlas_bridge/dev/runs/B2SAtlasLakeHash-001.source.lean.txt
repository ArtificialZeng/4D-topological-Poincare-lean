import Lake.Build.Trace

#eval do
  let sourceHash ← Lake.computeTextFileHash "/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/differential-geometry/DifferentialGeometry/Topology/Manifold/PartialDiffeomorph.lean"
  let objectHash ← Lake.computeBinFileHash "/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/differential-geometry/.lake/build/lib/lean/DifferentialGeometry/Topology/Manifold/PartialDiffeomorph.olean"
  unless toString sourceHash == "fa08e8e7bdca492a" do
    throw (IO.userError "DG source hash differs from Lake build trace")
  unless toString objectHash == "1605ac2f18821a1d" do
    throw (IO.userError "DG object hash differs from Lake build trace")
  IO.println s!"DG_PARTIAL_DIFFEOMORPH_TRACE_MATCH source={sourceHash} object={objectHash}"
