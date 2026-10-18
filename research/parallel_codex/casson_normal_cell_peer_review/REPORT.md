# Independent review — NormalWholeChart

**FINAL PASS.** Independently read the complete frozen source, checked the actual normal-neighborhood and canonical straightening interfaces, and rebuilt the new source with official Lean 4.35.0 to an initially empty independent object prefix. No author proof, environment, object, or earlier source was modified.

Source: `casson_normal_cell/NormalWholeChart.lean`  
SHA-256: `f517e916fd109d895c965e0c47576742dd4c9311d1c31d3af57d8fbfe1877f9a`.

## Mathematics and interfaces

The product radial map is formed in the fixed real coordinates `CocoreBall.linearCoordinates`. Mathlib's `univBall` has entire source: for positive radius it is the actual open ball chart; for nonpositive radius it is translation. Consequently the all-real-τ open-embedding theorem is valid. The actual use separately produces a positive τ from the genuinely open `normalTimeRegion r` containing zero, using r>0, so its whole image is in the intended time region.

The second radial factor has target the open disk of `expandedRadius`. The old HandleDisk has a strict margin inside that disk, including every boundary point. Its inverse radial coordinates are therefore genuinely continuous on the entire old closed disk. Compactness gives one positive R strictly bounding every old preimage. The scaled old points `R⁻¹ • oldDiskCoordinates d` lie strictly inside the unit three-ball; no disk-edge point is dropped.

The whole Euclidean chart is the actual composition of nonzero scaling, the product radial open embedding into `normalOpenSource r`, and the SAME supplied actual N. Its open embedding is proved from those three genuine factors. This complete E3 chart is directly supplied to the existing canonical `WholeChartStraightening.exists_chart_straightening`; no new complementary-ball or global-homeomorphism input is introduced, and three-dimensional Schoenflies is not reconstructed in the new source.

For every unit closed three-ball parameter x, the resulting H has the stated pointwise formula on that same chart. The old compression-disk formula then follows by exact cancellation of R/R⁻¹, the genuine inverse radial identity on the whole old disk, and the supplied coordinate equality at normal time zero. The same H is used in both formulas. This is stronger than an image-set equality and preserves every old disk parameter.

The generic theorem explicitly takes N/hN/hzero as normal-neighborhood data. The actual theorem eliminates them by calling the independently accepted `exists_actual_normal_neighborhood sign`, and discharges r>0 from the accepted actual radius theorem. Its only new geometric input is the actual single-generator sign function `Fin 1 → Bool`. It does not claim an arbitrary finite-family construction.

The last development change merely renamed two unused existential proof binders; the entire final body and all ten public definitions/theorems were read. No mathematical blocker or repair request remains.

## Independent kernel and provenance checks

- Full source: exit 0, zero diagnostic bytes and no warnings.
- Compiled ownership census: ten public declarations, all included in `#print axioms`; no additional generated public declaration was omitted.
- Only `propext`, `Classical.choice`, and `Quot.sound` occur.
- 6,312 actual recursive headers, including implicit Init, and all 54,840 tracked hashes remain unchanged.
- 6,311 selected older modules and their real loader sidecars are reused read-only. Every selected research prerequisite is tied to exact accepted prior whole-source review provenance. Source and real cache targets, not merely import-name labels, are checked.
- The canonical/library closure (including the existing straightening theorem) is fixed by read-only source/cache snapshots. It was not freshly rebuilt in this gate. The selected cache records all match existing accepted histories; no unreviewed research fallback was admitted.
- The author's new NormalWholeChart objects were excluded. No new library build, proof source edit, or forbidden proof token occurred.

Independent session 80565 completed exit 0. Authoritative records are `evidence/verification.json`, `runs.json`, `compiled-declarations.json`, `AxiomAudit.log`, `cache-reuse.json`, `resolved-real-headers.json`, and the before/after hash maps.

## Scope

The accepted output is a genuine whole-E3 chart and a same-S3 homeomorphism with the complete unit three-ball formula and the full old compression-disk formula; the actual sign-only endpoint exposes the latter formula. It does not yet bound an entire marked outer torus inside the chosen unit chart cell or straighten that torus, and no preferred framing, ambient isotopy, arbitrary Casson-handle standardness, DET, or original Poincare conclusion is claimed. The τ/R and full-torus containment obligations remain for the separate torus consumer.
