import Lake.Build.Trace

#eval do
  for (src, wantSrc, obj, wantObj, mod) in [
    ("/Users/zeng/Lean4D-worktrees/codex-arc-assembly/stable435/formal/Poincare4D/Freedman/Casson/TreeRealization/ActualTreeRegions.lean", "232957943399e981", "/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/formal/.lake/build/lib/lean/Poincare4D/Freedman/Casson/TreeRealization/ActualTreeRegions.olean", "f3d6ad4d9e2790cb", "Poincare4D.Freedman.Casson.TreeRealization.ActualTreeRegions"),
    ("/Users/zeng/Lean4D-worktrees/codex-arc-assembly/stable435/formal/Poincare4D/Freedman/Casson/TreeRealization/ActualFiniteCaps.lean", "0e5003a54bff4a7f", "/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/formal/.lake/build/lib/lean/Poincare4D/Freedman/Casson/TreeRealization/ActualFiniteCaps.olean", "e6882b9d2417055f", "Poincare4D.Freedman.Casson.TreeRealization.ActualFiniteCaps"),
    ("/Users/zeng/Lean4D-worktrees/codex-arc-assembly/stable435/formal/Poincare4D/Freedman/Casson/TreeRealization/ArbitraryChildReplacement.lean", "05437120e4fffc02", "/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/formal/.lake/build/lib/lean/Poincare4D/Freedman/Casson/TreeRealization/ArbitraryChildReplacement.olean", "a18b82baa3ce5c53", "Poincare4D.Freedman.Casson.TreeRealization.ArbitraryChildReplacement"),
    ("/Users/zeng/Lean4D-worktrees/codex-arc-assembly/stable435/formal/Poincare4D/Freedman/Casson/FiniteCancellation/ExplicitCorrectedAttachment.lean", "f0c9d4b516acc72e", "/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/formal/.lake/build/lib/lean/Poincare4D/Freedman/Casson/FiniteCancellation/ExplicitCorrectedAttachment.olean", "3a2bbe3ee8b7dc43", "Poincare4D.Freedman.Casson.FiniteCancellation.ExplicitCorrectedAttachment"),
    ("/Users/zeng/Lean4D-worktrees/codex-arc-assembly/stable435/formal/Poincare4D/SolidTorusCoordinates.lean", "dc6dce0731e6ac1a", "/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/formal/.lake/build/lib/lean/Poincare4D/SolidTorusCoordinates.olean", "c11e8456d41a6ec0", "Poincare4D.SolidTorusCoordinates"),
    ("/Users/zeng/Lean4D-worktrees/codex-arc-assembly/stable435/formal/Poincare4D/FiniteKinkBoundaryAtlas.lean", "82d84520d4a4fe00", "/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/formal/.lake/build/lib/lean/Poincare4D/FiniteKinkBoundaryAtlas.olean", "8a091ff1b9c7d900", "Poincare4D.FiniteKinkBoundaryAtlas")
  ] do
    let srcHash ← Lake.computeTextFileHash src
    let objHash ← Lake.computeBinFileHash obj
    unless toString srcHash == wantSrc && toString objHash == wantObj do
      throw (IO.userError s!"Lake hash mismatch for {mod}")
    IO.println s!"STABLE_SOURCE_OBJECT_MATCH {mod} {srcHash} {objHash}"
