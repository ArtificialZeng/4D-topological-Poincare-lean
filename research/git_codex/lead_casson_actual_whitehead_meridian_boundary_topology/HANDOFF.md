# Whitehead meridian boundary topology handoff

The exact target and original signed-core application passed the official
Lean guard. Proof commit `909ff75fbf1a9aa75dfbed4c2791c676f1fb4221` has base `ce3a359f2fd43e2eb67c399d816e885cea3a1b78`. The accepted
disk-cut consumer is bound to integration `7a1767bb88`.

Import `WhiteheadBoundaryNonseparation` and use
`Poincare4D.ActualDesignDatum.WhiteheadDiskCut.signedCore_intersects_actual_essential_disk`
with the original disk, its boundary product bicollar, and the essentiality
witness. The proof of the surface implication is
`essentialBoundaryNonseparation_holds`.

The local bundle contains the two commits under `refs/heads/codex/actual-whitehead-meridian-boundary-topology`.
The build and exact source/object bindings are in `VERIFICATION.json`.
Independent acceptance is pending.
