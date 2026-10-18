# Actual global inward collar

Frozen source: `formal435/Poincare4D/GlobalPlumbingInwardCollar.lean`, SHA-256 `fcd5efeffea95f9428d8241735f1eac3aa3efd6395ffdefd7cf0e3e8efc21700` (306 lines, 35 public declarations).

Actual Lean 4.35.0-rc3 build: 3429 jobs, zero warnings. Fresh direct-source and all 35 public axiom checks succeed with zero warnings and only the three standard axioms. Source hash is unchanged. Evidence is recorded in `build.log`, `kernel.log`, `Axioms.lean`, `axioms.log`, and `verification.json`.

The endpoint `collarHomeomorph negative` is an actual homeomorphism

`(sideBoundary negative × Ico 0 1) ≃ₜ offCoreAndCollar negative`.

The forward map is exactly the existing actual global homotopy, evaluated at the chosen boundary point and time. The inverse reads time as `1-height`, normalizes the actual nonzero local/outside radial coordinates, and returns the resulting actual unit-height boundary point.

Normalization descends through the actual two-piece quotient. Both signed port identifications are checked from actual radial formulas. The total normalization function is set equal to the identity at the excluded core only to make its raw quotient definition total; no continuity at the core is claimed. Continuity on the actual open target follows from the original quotient map's open-target restriction (expressed by `continuousOn_isOpen_iff`). No compactness is assumed for this open target.

The inverse identities are actual identities for the original homotopy: local/outside radial inversion recovers every target point, and normalization of the homotopy of every unit-height side-boundary point recovers that whole boundary point. The retained old collar is preserved in both directions, so the inverse lands in the prescribed side boundary away from it.

`collarToSpace` is consequently an actual open embedding into the original compact plumbing space, with range exactly `offCoreAndCollar`, and at time zero equals the original boundary inclusion pointwise. For any open subset N of the whole side boundary, the image of `N × Ico 0 1` is open in the ambient plumbing and contains N. This correctly provides neighborhoods at edge points of smaller closed attaching tubes; it does not claim that the image of a smaller closed tube product alone is ambient open.

The scope is this explicit actual plumbing model. The module does not prove corner-flattening after attaching two such models, a required zero-framing comparison, an infinite Casson-handle standardness theorem, or the four-dimensional Poincare endpoint.
