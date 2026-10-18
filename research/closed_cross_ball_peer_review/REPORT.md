# Independent review: actual closed cross to a Euclidean four-ball

**PASS.** Reviewer: `geometry_replacement`; author: `cell_stretching`. No author proof source, canonical file, reference source or configuration was edited.

All three final proof bodies were read completely. After the final author gate was personally checked, the official Lean 4.35.0 toolchain independently rebuilt `CrossGauge`, `ClosedCrossBall` and `ClosedCrossBoundary` into this review’s own fresh object directory. All three full-source logs are empty. All **45** public declarations (19 + 13 + 13), including the actual quotient consumer, were queried independently. Their axioms are a subset of `propext`, `Classical.choice`, `Quot.sound`; forbidden proof tokens and unresolved imports are absent. All **4980** actual import-header source hashes and **5018** tracked hashes stayed fixed. Exact proof locks match the final author manifest. The initial pre-count of 43 omitted two existing public declarations; the final source hashes did not change, and both final gates use all 45.

## Semantic findings

- `crossGauge` is the minimum of the two actual product-tube gauges. The exact membership test is for `KinkyPlumbing.closedCrossSet r R`, rather than an assumed ball or an assumed convex neighborhood. Its nonnegativity, strict positivity away from zero, positive real homogeneity and comparison with the product norm all follow from `0 < r ≤ R`.
- The output is the genuine Euclidean `E4`, through `StandardKirbyReference.realCoordinates`. The product sup norm is used only for gauge estimates; it is not mistaken for the Euclidean sphere norm. The actual Euclidean squared-norm formula and coordinate homogeneity were checked against their definitions.
- The formula at the origin is explicitly zero. Continuity there follows from the exact identity `norm(radialMap p) = crossGauge p` and continuity of the gauge at zero. No unjustified continuity of a `0/0` quotient is used.
- Both inverse identities are proved for actual ambient points, with the zero and nonzero cases separated and all required nonzero denominators established. The bundled map is then a genuine homeomorphism of the compact cross onto the Hausdorff Euclidean closed unit four-ball. Inverse continuity is deduced only after the explicit inverse identities.
- The entire ambient frontier is characterized by gauge one. The proof of the strict interior direction uses an actual nearby radial dilation to exclude every gauge-one point, including concave corners. The image of the full frontier is exactly the full unit sphere; the interior/closed-ball tests are exact.
- The formulas remain valid in the edge case `r = R`. No proof requires a strict inequality there. The signed exchange preserves the gauge by actual coordinate/norm calculations. The final `plumbingHomeomorph` genuinely composes the existing closed signed quotient realization with the radial homeomorphism. Its outer-solid-torus formula retains every point of the whole closed normal disk.

## Scope

No defect or repair request was found. This establishes the actual local/extended closed-cross ball model and its complete boundary equations. It does not identify `CutParent.CutSpace` with that cross, prove standard placement of the two complete co-core disks in the four-ball boundary, transport the actual full generator tube to an independent dotted-slice-complement pair, or establish Kirby zero/preferred framing or ambient isotopy. Ambient orientation preservation is not asserted merely from the topological radial formulas.

Machine-readable commands, all 45 query names, axiom outputs, source locks and before/after complete closure hashes are in `evidence/verification.json`, `evidence/AxiomAudit.lean`, the three source logs and the hash manifests.
