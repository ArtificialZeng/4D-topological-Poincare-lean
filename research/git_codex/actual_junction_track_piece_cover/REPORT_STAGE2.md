# Original junction cover: geometric stage and exact conditional assembly

Status: **PASS_WITH_SCOPE; full original target still awaits the actual LOCAL inverse producer.**

Unconditional `Poincare4D.ActualJunctionTrackPieceCover.geometric_junction_cover` now produces a uniform positive chart-coordinate radius and finitely many GLOBAL native C-infinity planes with COMPACT parameter sets. It covers every actual junction source point in that radius with imaginary first coordinate nonpositive and actual `jPolarC` phase equal to pi/2. Both signs and junctions are quantified. Radius zero and angular endpoints are included.

`junctionTrackPieceCover_of_localInverse` has the exact compiled type `junctionLocalInverseTarget → junctionTrackPieceCoverTarget`. It consumes this real geometric producer and Claude's actual outside-half producer (proof `71c98891c`, handoff `b047607a7`), chooses the minimum parameter radius, and combines the finite families. The only explicit input is the frozen actual LOCAL inverse leaf delegated to Claude. This conditional theorem is not presented as the full original target.

## Proof route

1. `JunctionSmoothGraph`: obtain a graph smooth on one OPEN neighborhood, not merely smooth to infinite order at a point. The derivative of the phase in the normal variable is diagonal `(jSide/2,1)` at every radius-zero angle, hence invertible. The existing open inverse theorem is applied on a neighborhood where the whole derivative remains invertible.
2. `JunctionAngularSectors`: local weight zero, middle smooth ratio, and outside weight one form an OPEN cover of the CLOSED angular interval `[0,pi]`. Their formulas agree with actual `jPolarC` for nonnegative radius. At radius zero the original slice identities handle the corner exactly.
3. `JunctionLocalPlane`: a smooth bump clamp stays inside the common open graph domain AND the actual chart source. Each angle yields a globally smooth native plane that agrees on a COMPACT closed ball with the actual chart image of its graph. All nearby fixed-phase points are covered by IFT uniqueness.
4. `JunctionPolarReadout`: unconditional complex polar identities reconstruct every actual point with first imaginary coordinate nonpositive, including zero and both axes. The argument is only chosen pointwise; no continuity at zero is claimed. Distance from the reconstructed blow-up point to the compact angular axis is at most twice the original chart distance.
5. `JunctionGeometricCover`: compactness of `{((0,A),0) | A∈[0,pi]}` gives a FINITE subcover of the open graph neighborhoods. A positive metric thickening of that compact axis is contained in their union, yielding a UNIFORM chart radius. Each chosen parameter set remains a compact closed ball.
6. `JunctionTrackAssembly`: actual outside-half producer and the frozen local-inverse implication are assembled with the geometric cover. Original `truncC3Map`, original circle parameter, time zero, both junctions and both signs remain in the exact target.

## Validation

Official Lean 4.35 source-bound builds: SmoothGraph-002, AngularSectors-002, LocalPlane-004, PolarReadout-003, GeometricCover-002, TrackAssembly-001, AuditJunctionGeometry-003. `GEOMETRY_STAGE2_VERIFICATION.json` records current source/snapshot/log/object hash checks and receipt hashes. The current target is `JunctionLocalInverseTarget-001`, frozen in `957e7cdf6`.

The gate audits **91 owned declarations including 31 generated declarations**, all standard three axioms, with no owned axiom/unsafe/partial/implementedBy. The transitive producer closure has 86074 constants and no unsafe/partial constant; five core implementedBy entries are counted. It checks direct supplier use and the exact conditional signature. Harmless style/unused-tactic warnings remain; no proof errors or sorry occur in the successful sources.

No whole original theorem, disk immersion, Whitney, DET, Casson or Poincare claim is made. The next concrete action is to import Claude's actual `junctionLocalInverseTarget` producer and discharge the sole explicit input in a final exact-target module, then rerun the full supplier/closure gate.
