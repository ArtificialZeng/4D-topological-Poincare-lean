# CL-003-WHDEFINING — build record and handoff

- Source: `research/git_claude/shrinking/WhiteheadDefining.lean` (179 lines), sha256 `75c6a77c7e6afd8f9827495fab661a34dc3da90c88c3a6c1935e675bf30e577a`. Imports
  `WhiteheadStages` (`d0fbb996`, unchanged `wStage`/`stageChart`/`relPlane`) and `DefiningSequence` (unchanged).
- Command: `bash leancheck.sh <abs path>` = official Lean 4.35.0
  (`/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/toolchains/lean-4.35.0-darwin_aarch64/bin/lean`,
  `-DautoImplicit=false -DmaxHeartbeats=8000000`) with the pinned read-only LEAN_PATH (same policy as
  `tools/lean_check.py`). Result: exit 0, zero errors, zero warnings (log: `compile-run-01.txt`).
- Axioms (in-source `#print axioms`): `definingSequenceData_wStage` and `shrinkableRel_wStage` depend only on
  `propext`, `Classical.choice`, `Quot.sound`.
- Terminals, exactly as specified:
  `whiteheadContinuum : Set Ambient := ⋂ k, wStage k`;
  `definingSequenceData_wStage (π) (hπ : Continuous π) (hfib : ∀ x y, π x = π y ↔ x = y ∨ (x ∈ whiteheadContinuum ∧
  y ∈ whiteheadContinuum)) : DefiningSequenceData π wStage`;
  `shrinkableRel_wStage` (same hypotheses) `: ShrinkableRel π relPlane`.
- Proof: stages compact and connected (images of `solidTorus 2` under the actual charts), nested; the continuum is
  nonempty, compact and connected (`isPreconnected_iInter_of_nested`, proved here); fibre fields from `hfib` and
  connectedness; `small` by a subsequence argument inside the compact first stage with `π` constant on the
  continuum (no diameter assumption in `Ambient`); then `shrinkableRel_of_definingSequence` +
  `shrinksInside_rel_wStage`. No compact-domain theorem on `Ambient` is used.
- Unresolved (not claimed): existence/metrization of a quotient `π` with `hfib`; the near-homeomorphism
  conclusion (needs compactness or localization); the general design (see `DesignTree.lean`, `d07d4d52`) and
  Theorem 8.1.
