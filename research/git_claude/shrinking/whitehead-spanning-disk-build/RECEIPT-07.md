# Compile and axiom receipt 07 — CollarFiber + CollarRetained (CL-WHITEHEAD-COLLAR-TRUNCATION, root's contract)

- `research/git_claude/shrinking/WhiteheadSpanningDiskCollarFiber.lean`, 293 lines,
  sha256 `3ac80d0885557e115fb5c0a7b2f6ce48559c582fd1885726de96721c8a9344b8`, import `WhiteheadSpanningDiskCollarTrunc`
  (sha256 `d596dc69…bd1617`, unchanged since receipt 06).
- `research/git_claude/shrinking/WhiteheadSpanningDiskCollarRetained.lean`, 301 lines,
  sha256 `2fd93ef59e7c51bcd5927d83467162aadb2a79ce761fb50284a049cc19d03d92`, import `WhiteheadSpanningDiskCollarFiber`.
- Compiler and environment as in receipt 01 (official Lean 4.35.0, pinned stable435 caches, only the two new modules
  compiled). Final results: exit 0, empty output, for both. Repairs were local proof steps (an affine cancellation by
  `div_mul_cancel₀`; a heredoc `\\` in a set difference; destructured points for the distance computations; a
  convoluted `▸` replaced by a direct proof).
- Axioms (`AxCheckWSDCR.lean.txt`, output `axioms-run-07.txt`): all 46 theorems of the two files depend on exactly
  `[propext, Classical.choice, Quot.sound]`; no `sorryAx`; no `sorry`, `admit` or `axiom` in either source.
- Typed contract: `CollarTruncContract.lean` (commit `576fc197`) restated verbatim in `CollarTruncContractProof.lean`
  (checked by `diff`), which proves `collarTruncationTarget_holds : CollarTruncationTarget` from
  `collar_truncation_contract`; official Lean 4.35 exit 0; axioms `[propext, Classical.choice, Quot.sound]`
  (`trunc-contract-proof-run.txt`).
