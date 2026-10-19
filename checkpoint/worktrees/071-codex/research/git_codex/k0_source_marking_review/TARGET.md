# Exact K0 source-marking review

Targets: the immutable `0fc9f7a47a6dcb82fa2e4a9aec38deeae07b418b` TowerConsumer blob and necessary conditions for its literal `Poincare4D.Consumers.K0Statement`.
The K0 section is byte-identical to `eb24fd835902252139c24d7d0c44e7b9700f1c1a`; only `stepTo` outside K0 changed to Nat.rec.

For arbitrary target Y, injective H and the literal fixed source equality
`∀ x : closedBall (0:ℂ) 1, H (coreDisk sign (scaleToSource n x)) = f x`,
every distinct pair with equal f-values is exactly one of the n canonical opposite-label source-center pairs, rescaled by `outerRadius n`. In particular both source imaginary parts vanish and its entire fiber has at most two members.
Specialize these implications to the actual candidate K0Statement, rather than defining a substitute contract.

A polynomial `z ↦ (z², z(z²−(i/2)²))` supplies an exact off-real-axis double pair and hence has no such fixed-source marking. This auxiliary algebraic result does NOT claim that a complete KinkyImmersion instance has been supplied, and does NOT prove `¬ K0Statement`.

No author-source edits, no Git writes, no mathematical axioms, no sorry. Fresh compilation of selected snapshot plus this necessary-condition source; all native-owned declarations including private/generated must be safe with only propext/choice/Quot.sound. Reused canonical/reference/package source/main cache hashes are locked for this run, not freshly rebuilt or globally re-audited.
