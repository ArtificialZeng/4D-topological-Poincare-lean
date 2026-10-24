# Freeze — CL-ACTUAL-ANNULUS-INTERSECTION-SUPPORT-COVER

Built by `environment/build.py`: Target-001 and Raw-001, exit 0, zero warnings, std3.
- Hashes: `TARGET_FREEZE.json`. Generator: `spec/gen_target.py`.
- The official Target is byte-identical to probe run `001-TargetProbe`.
- Only import: root's sealed `TerminalCompactChartMain` (`b8153fb6f`). No new definitions.

## The target `annulusIntersectionSupportCoverTarget`

For every original `n`, `sign`, `k` with `0<r<s<1`, ANY compact `A`, ANY OPEN `U`, and `A ∩ range nativeBand ⊆ U`
(the ONLY geometric premise), there exist `m` and, indexed by `Fin m`, charts `i`, centres `c` and radii
`0 < ρ₁ < ρ₂ < ρ₃` with:
1. `closedBall (c j) (ρ₃ j) ⊆ sourceSet (i j)`;
2. `chartMap (i j) '' (val⁻¹' closedBall (c j) (ρ₃ j)) ⊆ U`;
3. `A ∩ range nativeBand ⊆ ⋃ j, chartMap (i j) '' (val⁻¹' ball (c j) (ρ₁ j))`;
4. each outer image is compact and `Disjoint` from the WHOLE `FiniteKinkBoundary.boundarySet`;
5. at every outer closed ball, the FULL instantiated one-chart band localization of `cf1c23d39`: compact pieces,
   C∞ coordinates in the ball, the literal `θ`, the exact parameter-set equality, the full mark, and the exact image
   equality.

There is no cover, atlas-point, radius, localization or interiority input. `m = 0` is allowed. `range nativeBand` is
not replaced by a model.
