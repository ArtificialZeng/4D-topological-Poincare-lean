# HANDOFF: LEAD-CL-REVIEW-H1 (COMPLETE)

- Deliverable: `REVIEW.md` in this directory. The verdict table is at the top.
- **Overall verdict: PASS_WITH_SCOPE.** Q1 PASS_WITH_SCOPE, Q2 PASS, Q3 PASS_WITH_SCOPE, Q4 PASS_WITH_SCOPE. No BLOCKER and
  no MAJOR.
- Compiled evidence: `source/RevH1Checks.lean`, official build `build/RevH1Checks-002.json`, exit 0, standard axioms only.
  - `improveTarget_of_h1Target`: each leaf follows from H1Target, so the decomposition is exact.
  - `improveTarget_of_stageFree` and `ofSandwich`: the input stage is bookkeeping only.
  - `outside_iff`: band provenance is a level sandwich, and `src` is decorative.
  - `bottom_mem_frontier` and `top_mem_frontier`: the boundary strata of `neatLevelTarget`.
- ARGUED only:
  - the interior stratum of `neatLevelTarget`;
  - the truth of I2–I5, which is Freedman's argument;
  - fit with the H2 R4 definitions (`BlueprintR4`/`ChunkProvenanceR4`), which could not be located.
- Required changes R1–R5 are in REVIEW.md. The most important is R2: freeze the handle sub-leaf before assigning I2–I5.
- Build attempt `-001` failed after a cosmetic edit. It is non-evidence.
