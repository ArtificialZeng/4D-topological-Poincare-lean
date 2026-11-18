import Lake.Build.Trace

/-- These are Lake content hashes recorded at compilation time. -/
def verifyCachedFiles : IO Unit := do
  let rows ← IO.FS.lines "build/cache-pairs.tsv"
  for row in rows do
    match row.splitOn "\t" with
    | [name, src, input, obj, output] =>
        let sourceHash ← Lake.computeTextFileHash src
        let objectHash ← Lake.computeBinFileHash obj
        unless sourceHash.hex == input && objectHash.hex == output do
          throw <| IO.userError s!"Cache/source mismatch {name} source={sourceHash.hex}/{input} object={objectHash.hex}/{output}"
    | _ => throw <| IO.userError "Invalid cache binding row"
  IO.println s!"CACHE_CONTENT_PASS pairs={rows.size}"

#eval verifyCachedFiles
