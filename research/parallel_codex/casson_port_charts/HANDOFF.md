# Actual closed-port ambient charts

Author fresh verification passed: four complete sources, 31 public declarations,
zero diagnostics or warnings, and only the standard three axioms. The official
compiler used was Lean 4.35.0. Independent review is pending.

## Exact consumer and scope

`Poincare4D.CassonPortAmbient.outside_port_local_flat` covers every point of
either complete original outside port circle, for either sign, outside the
whole closed attaching tube. It constructs an actual ambient partial
homeomorphism from the same unit S3 to E3. Throughout its entire open source,
membership in the **whole original finiteSpanningDisk** is equivalent to the
third coordinate being zero. It uses the old radius and old cancellation
coordinates through A7's `sphereParent`; it does not replace the embedded disk.

The inputs are the original outside base point, its port-circle equation, and
the geometric closed-tube exclusion. A desired chart, product neighborhood,
flatness certificate, phase representation or modified embedding is not input.
The tube boundary itself remains the responsibility of the existing cap charts
and the separately developing complete region-classification proof.

## Proof components

- `PortPhase.lean` extends the actual outside phase across the open port annulus
  by the explicit radial projection `x ↦ max(portRadius, norm x)/norm x • x`.
  The annulus stays away from zero. Above the port it is the original outside
  phase; below the port it is precisely the signed Hopf-product phase, with
  both signs and both ports retained.
- `PortSurface.lean` proves the entire original marked-page equation on the
  canonical boundary seam chart. Low-side cancellation uses the nonzero base
  coordinate and the actual signed plane twist. High-side membership is the
  original graph. The other outer-annulus component is excluded by actual
  local/outer disjointness or the strict base norm bound, respectively.
- `PortCharts.lean` uses an open E3 domain with the first two coordinates in
  that annulus and the third in (-1,1). Multiplication of the true varying phase
  by `Circle.exp` of the third coordinate is continuous and injective on this
  interval. Restricting by the complement of the whole closed tube preserves
  openness. The accepted old compression membership equivalence, followed by
  invariance of domain, gives the actual ambient chart and whole-disk equation.
  `port_annulus_local_flat` covers the entire open annulus, including the port
  circle; `seam_marked_local_flat` proves the phase representation from ordinary
  marked-page membership.
- `PortCoverage.lean` sets `x = z - center b` at an arbitrary original outside
  port point. `pagePoint_port_eq` proves equality to its original outside graph
  using the high-side seam equation, with the original base and normal
  parameters. `outside_port_local_flat` is the direct geometric terminal.

## Evidence and reuse

`source-freeze.json` fixes the four source hashes. `evidence/verification.json`
records the actual terminal fresh4/all31 result (session 90505, exit 0).
The gate starts with empty new objects and excludes preliminary author objects.
The compiled module-ownership census agrees with all 31 public declarations;
there are no extra generated public declarations. Every private helper remains
within the complete source builds.

Three A7 modules are consumed from its independent review objects:
`ActualUncutBoundary`, `PageChartFromCoordinates`, `FiniteOuterDiskRead`.
Their frozen source hashes, successful independent output paths and frozen
object hashes are checked. Other old sources and actual selected loader
artifacts are checked against the independently accepted A7 dependency record.
The actual header closure includes Init (6292 sources); all 54766 tracked
source/configuration/cache hashes remain unchanged. Old dependencies are
reused, not rebuilt. No canonical, reference or old proof source was edited.

This is not yet a complete cover theorem, coherent global normal neighborhood,
whole retained-solid-torus pair recognition, Casson standardness, DET, the
proper five-dimensional product theorem, or the original 4D endpoint.

`full_original_theorem_proved=false; submitted=false`.
