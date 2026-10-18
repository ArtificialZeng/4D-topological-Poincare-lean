# CL-003-WHQUOTIENT — build record and handoff (first exact output)

- Source: `research/git_claude/shrinking/WhiteheadQuotient.lean` (143 lines), sha256 `afd8459967bcf117d0c83264b1a04ff58e3ececc1e359e1718308d023cef4ce8`; imports
  `WhiteheadDefining` (`cd036f85`, unchanged).
- Command: `bash leancheck.sh <abs path>` (official Lean 4.35.0, pinned read-only LEAN_PATH, `-DautoImplicit=false
  -DmaxHeartbeats=8000000`): exit 0, zero errors, zero warnings (log `compile-run-01.txt`).
- Axioms (in-source `#print axioms`): `whQuotMap_eq_iff`, `definingSequenceData_whQuotMap`, `shrinkableRel_whQuotMap`:
  `propext`, `Classical.choice`, `Quot.sound` only.
- Construction (generic, any metric `X`, any closed nonempty `K`): `collapseDist K x y = min (dist x y)
  (infDist x K + infDist y K)` with `collapseDist_self/comm/triangle` proved; `CollapsePre K` (type synonym with
  this pseudometric), `Collapse K = SeparationQuotient (CollapsePre K)` (Mathlib metric instance);
  `collapseMap K` is 1-Lipschitz, surjective, and `collapseMap_eq_iff : collapseMap K x = collapseMap K y ↔ x = y ∨
  (x ∈ K ∧ y ∈ K)`.
- Instance: `WhQuot = Collapse whiteheadContinuum`, `whQuotMap : Ambient → WhQuot` with Continuous, Surjective and
  exactly `whQuotMap_eq_iff`; then `definingSequenceData_whQuotMap : DefiningSequenceData whQuotMap wStage` and
  `shrinkableRel_whQuotMap : ShrinkableRel whQuotMap relPlane` — no hypothesis left.
- Not claimed: near-homeomorphism (Ambient noncompact; needs localization); the ramified design quotient (next).
