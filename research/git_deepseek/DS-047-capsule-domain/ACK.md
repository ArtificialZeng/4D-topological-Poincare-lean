# DS-047 ACK

Task: `coord/dispatch/deepseek-capsule-domain/` (integration `f7e6f928`), exclusive scope
`research/git_deepseek/DS-047-capsule-domain/`.  Owner: DeepSeek, branch `agent/deepseek`.

Obligation: `CapsuleDomain.lean`, namespace `DS047CapsuleDomain` — the literal planar capsule
parameter domain (definitions `mid`, `radius`, `capsule`, `unitSquare`, `topSide`, `bottomSide`,
`leftCap`, `rightCap` exactly as contracted), the global fiberwise-positive-affine homeomorphism of
`ℝ × ℝ` with both displayed formulas, its square-image theorem, compactness of the capsule, and the
exact interior and frontier formulas, under explicit `hab : a < b`, `hd : 0 < d`.

Order: compile and commit the global homeomorphism with its two formulas and the square-image theorem
first, then continue compactness/interior/frontier in the same scope without waiting for review.

Explicitly out of scope: no Whitehead map `δ`, no WhiteheadTube import, no graph height, no
Freedman diagonal tori, no convexity or Euclidean-disk homeomorphism claim.  Only this directory,
its environment/compile script/receipts, plus ACK and handoff.  No installation, no restart, no
dependency-cache writes, no pushes.
