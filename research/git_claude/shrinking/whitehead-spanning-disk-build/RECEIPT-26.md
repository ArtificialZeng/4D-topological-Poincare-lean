# Compile and axiom receipt 26 — WhiteheadWhComponents.lean (the components of Wh are the slices)

- Source: `research/git_claude/shrinking/WhiteheadWhComponents.lean`, 224 lines, sha256 `5bb7753fbde58b157bd63c6a38418a3c5b02c4d6d3386deb1e5c0f8aac2450ec`. It has 10
  theorems and the definition `whSet`.
- Import: frozen `WhiteheadWhSlices` (`443a83ef`). This is my own continuation of handoff 25; root asked for it to
  be finished and preserved. No earlier file was edited.
- Compiler: official Lean 4.35.0, `leancheck-upper-diagonal-path.sh`. Result: exit 0, empty output, on the first
  attempt.
- Control: a copy whose final contradiction in `isPreconnected_iInter_of_antitone` is replaced fails with an error
  and exit 1.
- Axioms (`AxCheckWWC.lean.txt`, output `axioms-run-26.txt`): every entry is exactly
  `[propext, Classical.choice, Quot.sound]`. There is no `sorryAx`, and the source contains no `sorry`,
  `admit` or `axiom`.
- Content:
  - `isPreconnected_iInter_of_antitone`: nested compact preconnected sets in a T2 space have a preconnected
    intersection. The proof uses `SeparatedNhds.of_isCompact_isCompact` and
    `IsCompact.elim_directed_family_closed`.
  - `isConnected_stageT`, `isConnected_rotStage`, `isPreconnected_whSpatial`.
  - `exists_notMem_cantorSet_between`: there are common DS045 cells at every depth, or else the open gap of a
    shared cell separates the two points.
  - `cantorSet_subsingleton_of_isPreconnected`.
  - `whSet` (`⋂ X_n` of the prototype), `isPreconnected_whSlice`, and
    `connectedComponentIn_whSet : connectedComponentIn whSet x = whSlice x.2.1`.
  - `exists_outer_family_components`: Freedman's (3)/(4) for the actual components of `whSet`.
