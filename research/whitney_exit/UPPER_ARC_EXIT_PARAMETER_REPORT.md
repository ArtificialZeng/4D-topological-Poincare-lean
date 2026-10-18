# Actual upper-arc exit parameter

Author: `cell_stretching`, 2026-10-17. **Official Lean 4.35 author FINAL PASS**.

Frozen `UpperArcExitParameter.lean` SHA: `aa6654395f5548cc465374aa895cd25ee7a5cf2c405ad11ff3eb69c4865645a9`.

Fresh complete-source compilation produced no diagnostics or warnings. All four public declarations were queried; only `propext`, `Classical.choice`, `Quot.sound`. One private unit-upper-circle helper is covered by full-source compilation. All 13 explicit source/object/config/checker hashes stayed unchanged. Actual gate 18886 completed with exit 0. Evidence and exact commands: `upper-arc-evidence/verification.json`. This is an author check using cached verified earlier parameter/band modules and historical prerequisites, not an independent peer review or complete import-closure rebuild. The same-directory object is available.

## Exact public interfaces

Namespace `Poincare4D.WhitneyExit.UpperArcExitParameter`:

- `circle_data t ht`, for `ht : t∈Ioo (-1) 1`, proves ‖UpperArc.circle t‖=1, strictly positive imaginary coordinate, exact fixed-point identities under both phi and psi, and nonmembership in the two actual corners.
- `exitParameter t u` is the literal scalar formula `(boundaryCurve (UpperArc.circle t) u).re / (1 + (boundaryCurve (UpperArc.circle t) u).im)`.
- `exitParameter_data t ht` constructs `V : Set ℝ`, `IsOpen V`, `0∈V`, `ContDiffOn ℝ ∞ (exitParameter t) V`, the exact value r(0)=t, nonzero `deriv r 0`, and genuine neighborhood equalities `phi(boundaryCurve q u)=UpperArc.circle(r u)` as well as neighborhood membership r(u)∈(-1,1).
- `exists_avoiding_exceptional E hE` constructs t∈(-1,1) whose actual UpperArc.circle t avoids the **entire** `exceptionalParameters E = corners ∪ psi '' E`. It requires only finiteness of E, not an additional E⊆closedHalfDisk condition.

The common smooth neighborhood V is the actual nonzero-denominator set. The output is deliberately stronger than merely `ContDiffAt ℝ ∞ r 0`, since pointwise C∞ in this library does not itself supply one common smooth neighborhood for a later global extension.

## Actual proof

For a unit upper-circle point z, the norm equation proves `height z=(Im z)^2`. Positivity gives the actual square-root branch, so psi z=z and the previously proved half-disk inverse identity yields phi z=z. For UpperArc.circle t, strict t∈(-1,1) proves Im>0, hence excludes both corners. No global injectivity of phi is invoked.

The standard rotated boundary curve is already globally smooth and has constant norm one. Its positive imaginary coordinate at u=0 stays positive on an actual neighborhood. The existing actual inverse circle-coordinate theorem writes each such unit upper point as UpperArc.circle s; its `circle_parameter` identity identifies s with the literal r(u). This proves an actual neighborhood equality of the entire rotated curve with the upper-arc reparameterization. The phi fixed-point identity supplies the requested phi equality on that same neighborhood.

Numerator and denominator are globally smooth; division on the open nonzero-denominator domain gives the fixed `ContDiffOn ∞` neighborhood. Differentiating the true circle-reparameterization germ uses the existing `hasDerivAt_circle` and the real chain rule. If r'(0)=0, the actual boundary-curve derivative would vanish. The existing derivative is q*I, which is nonzero because ‖q‖=1. This proves nonzero derivative without a new radial Jacobian computation. The genuine fixed smooth neighborhood also gives continuity and eventual r(u)∈(-1,1).

Finally the entire parameter exception set is finite. Global injectivity of the existing rational UpperArc.circle makes its preimage finite, while the real open interval (-1,1) is infinite. A point outside that finite preimage is selected. The exception set is neither shrunk nor replaced by just corners.

## Scope

This supplies actual source parameters for the stationary exit construction. It does not produce the stationary-source lift, its global smooth extension, the tangent-plane noncontainment certificate, or ExitData itself; those are separate consumers of the exact outputs here. It does not infer an ambient Whitney move or resolve the complete four-dimensional theorem. Frozen earlier sources, references, canonical modules and the shared environment were not changed.

Reproduce: `python3 research/whitney_exit/verify_upper_arc.py`. The direct development environment is `upper-arc-environment.json`; the actual fresh gate uses `upper-arc-gate-environment.json` and records its full environment under `upper-arc-evidence/`.
