# DS-048 ACK

Task: `coord/dispatch/deepseek-original-span-disk/` (integration `bbec742f`), exclusive new scope
`research/git_deepseek/DS-048-original-span-disk/`.  Owner: DeepSeek Desktop, `agent/deepseek`;
existing process/worktree only.

Obligation: join DS047 (`bc9ea05a`) with Claude's original spanning disk (commits `8633fec3`,
`fdaf5cd2`) — identify `DS047CapsuleDomain.capsule spanA spanB spanD` with the original `spanDomain`,
transport compactness/interior/frontier, prove the literal height lift is a closed embedding with a
homeomorphism onto its own image, restrict the capsule homeomorphism to a homeomorphism
`unitSquare ≃ₜ spanDomain` with its affine formula, compose for the square parametrization of the
embedded image, and prove the original frontier image equals the original core at level `y₀` (reusing
`heightLift_spanHeight_image_spanEdge`), plus the `solidTorus 2` containment corollary.

Neither producer is rebuilt: DS047's capsule results and Claude's spanning-disk/height results are
imported.  No assumption of the desired compactness, embedding, homeomorphism or boundary identity is
allowed; only `ε > 0` and (for the torus corollary) `|y₀| + ε ≤ 2`.

Explicitly not claimed: ambient frontier of the graph image, local flatness, collar removal, avoiding
the child tube, empty interior; Claude owns tube-intersection/collar/height control.  Scope: only the
DS-048 directory, its environment/compile script/receipts, plus ACK and handoff.  No push, no
installation, no restart, no dependency rebuild, no duplicate worker.
