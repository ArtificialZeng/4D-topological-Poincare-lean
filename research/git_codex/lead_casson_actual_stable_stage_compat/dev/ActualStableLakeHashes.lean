import Lake.Build.Trace
#eval do
  let source ← Lake.computeTextFileHash "/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/formal/Poincare4D/Freedman/Casson/TreeRealization/InfiniteCorrectedBlockCover.lean"
  let obj ← Lake.computeBinFileHash "/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/formal/.lake/build/lib/lean/Poincare4D/Freedman/Casson/TreeRealization/InfiniteCorrectedBlockCover.olean"
  unless toString source == "56bbf6429f1520f5" && toString obj == "6ef4273604a86812" do
    throw (IO.userError "stable435 source/object mismatch")
  IO.println "InfiniteCorrectedBlockCover source and object match the canonical Lake trace"
