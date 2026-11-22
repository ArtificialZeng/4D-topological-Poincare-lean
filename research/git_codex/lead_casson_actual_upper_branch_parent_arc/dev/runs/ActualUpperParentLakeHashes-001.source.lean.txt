import Lake.Build.Trace
#eval do
  for (src, wantSrc, obj, wantObj, name) in [
    ("/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/formal/Poincare4D/BoundaryPeriodicOutside.lean", "b766c1c43df81d1f", "/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/formal/.lake/build/lib/lean/Poincare4D/BoundaryPeriodicOutside.olean", "f6e6b02a96494d37", "Poincare4D.BoundaryPeriodicOutside"),
    ("/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/formal/Poincare4D/FiniteNormalCharts.lean", "cd1fa15b1297db98", "/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/formal/.lake/build/lib/lean/Poincare4D/FiniteNormalCharts.olean", "7c964627a633b2c2", "Poincare4D.FiniteNormalCharts"),
    ("/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/formal/Poincare4D/FiniteGeneratorCorridor.lean", "f94acec7cda5b4d4", "/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/formal/.lake/build/lib/lean/Poincare4D/FiniteGeneratorCorridor.olean", "777a38f681deee24", "Poincare4D.FiniteGeneratorCorridor"),
    ("/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/formal/Poincare4D/FiniteKinkAtlas.lean", "9b21c176ddc80719", "/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/formal/.lake/build/lib/lean/Poincare4D/FiniteKinkAtlas.olean", "a485e7b56b565059", "Poincare4D.FiniteKinkAtlas"),
    ("/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/formal/Poincare4D/FiniteOuterCoordinates.lean", "f279cd6f50e31841", "/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/formal/.lake/build/lib/lean/Poincare4D/FiniteOuterCoordinates.olean", "920b215628c8c6ac", "Poincare4D.FiniteOuterCoordinates")
  ] do
    let source ← Lake.computeTextFileHash src
    let object ← Lake.computeBinFileHash obj
    unless toString source == wantSrc && toString object == wantObj do
      throw (IO.userError s!"Canonical Lake hash mismatch for {name}")
    IO.println s!"STABLE_SOURCE_OBJECT_MATCH {name} {source} {object}"
