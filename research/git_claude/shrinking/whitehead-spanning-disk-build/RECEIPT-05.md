# Compile and axiom receipt 05 — WhiteheadSpanningDiskTubeCollar.lean (CL-WHITEHEAD-TUBE-PREIMAGE, completed milestone)

- Source: `research/git_claude/shrinking/WhiteheadSpanningDiskTubeCollar.lean`, 845 lines,
  sha256 `42b646bf433e484aa0beda529c85e28a0612a6f7a37a9c80083b1a6223aeb8b7`; single import `WhiteheadSpanningDiskTubeHatch`
  (sha256 `55a960e0…3ec87d`, unchanged since receipt 04).
- Compiler and environment exactly as in receipt 01 (official Lean 4.35.0, pinned stable435 caches, only the new
  module compiled). Final result: exit 0, empty output. Built in four compiled stages; repairs were local proof
  steps only (a duplicated rewrite; `positivity` not seeing `wtr > 0`; explicit product hints for `nlinarith`;
  replacing `field_simp`-then-`linear_combination` by explicit cancellation; `Icc` bounds made explicit; deprecated
  `Set.mem_setOf_eq`/`Set.restrict` replaced by `Set.mem_ofPred_eq`/`Set.domRestrict`; `haveI` → `have`).
- Axioms (`AxCheckWSDTC.lean.txt`, output `axioms-run-05.txt`): all 70 theorems of the file depend on exactly
  `[propext, Classical.choice, Quot.sound]`; no `sorryAx`; no `sorry`, `admit` or `axiom` in the source.
- Typed contract: `CollarContractProof.lean` restates `CollarPatternContract`/`CollarPatternTarget` with text identical
  to the contract committed in `8220d83d` (checked by `diff`) and proves `collarPatternTarget_holds :
  CollarPatternTarget` from `exists_original_tube_collar_pattern`; official Lean 4.35 exit 0; its axioms
  `[propext, Classical.choice, Quot.sound]` (`collar-contract-proof-run.txt`).
