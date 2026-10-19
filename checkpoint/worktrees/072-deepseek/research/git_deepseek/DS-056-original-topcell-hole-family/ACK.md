# DS-056 ACK

Task: `coord/dispatch/deepseek-original-topcell-hole-family/` (integration `714e262f`), exclusive source
`research/git_deepseek/DS-056-original-topcell-hole-family/OriginalTopcellHoleFamily.lean`, namespace
`DS056OriginalTopcellHoleFamily`, theorem `exists_original_topcell_hole_family`.  Owner: existing
DeepSeek session / `agent/deepseek`.

Obligation: for the selected finite set `T` of original five-cardinality relative faces, the original
top-cell charts `c s` (source `univ`, unit-ball image the actual derived cell), the prescribed radii
`0 < ρ s < 1/2` and the original outer chart `χ`, produce a genuine chart family `d` with
`d s x = χ (c s (ρ s • x))`, radius-two source containment, the exact unit- and double-radius hole
images, double-carrier containment in `χ '' cell`, compactness, and pairwise-disjoint, locally finite
doubled carriers, preserving the exact hole union.  No chart, radius or hole is reselected; the
carrier local finiteness and pairwise separation are proved, not assumed.

Reused: `disjoint_derivedNeighborhoodCell_space` (whole original cells), `Homeomorph.smulOfNeZero`,
`smul_closedBall`, `OpenPartialHomeomorph.trans_source`/`coe_trans`/`injOn`, `locallyFinite_of_finite`.
Do not redo DS025–027 shell isotopy; do not rewrite `OriginalPunctureWholeHoles` or add a wrapper.
Out of scope: no smoothing/S2/Poincaré claim, no cross-chart hole control, no full rebuild, new worker,
reinstall, restart or push.
