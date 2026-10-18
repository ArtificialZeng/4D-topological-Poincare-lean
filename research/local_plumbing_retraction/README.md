# Actual local closed-crossing retraction

`formal435/Poincare4D/LocalPlumbingRetraction.lean` proves an explicit strong deformation retraction of the actual `KinkyPlumbing.closedCrossSet r R` onto its two coordinate axes, for `0 ≤ r < R`. No retraction, homotopy, or framing conclusion is assumed.

For `C = R/(R-r)` it uses

```text
f(C,a,b) = min(1,max(0,C(a-b)/a)),
R(z,w) = (f(C,|z|,|w|)z, f(C,|w|,|z|)w),
H(t,p) = (1-t)p + tR(p).
```

The proof establishes `0 ≤ f ≤ 1`. When `a ≤ b`, the first factor is zero; therefore every retraction value is on an axis. The chosen `C ≥ 1` makes the axes fixed. Both coordinate norms decrease, so the retraction preserves each closed tube separately. Each tube is convex; hence the linear homotopy stays in the same tube and thus in the closed crossing, although their union need not be convex.

The scalar factor is not falsely asserted continuous at the origin. `continuous_scaled` proves continuity of its product with the coordinate: away from the zero first coordinate it uses ordinary continuous division, and at zero it uses `norm(scaled(z,w)) ≤ norm(z)` and the product-distance bound. This proves actual joint continuity of the retraction and homotopy.

At an outer port `|z|=R`, `|w|≤r`, the forward factor is exactly one and the reverse factor exactly zero. Thus `homotopy_outer` proves `H(t,(z,w))=(z,(1-t)w)`. The actual signed coordinate interchange commutes with the retraction, by preservation of norms and real linearity; `homotopy_signed_outer` proves the same normal contraction in the signed right chart. These are exact actual port formulas needed to glue to an outside normal contraction, not qualitative approximation statements.

`strongDeformationRetractAxes` packages the actual homotopy in the reference's `StrongDeformationRetract` interface, including fixation of every axis point at every time. The target `axisSet r R` is a subset of the actual closed-crossing subtype.

Lean 4.35.0-rc3 built the frozen module with 2518 jobs, no warnings and no errors. All 26 public definitions/theorems were independently queried for axioms and use only `propext`, `Classical.choice`, and `Quot.sound`, without `sorryAx` or an additional axiom. Commands, logs, and checked hashes are in `build.json`, `build.log`, `AxiomAudit.lean`, `axioms.json`, and `axioms.log`. Source SHA256: `b0d1edd40adfccdd273abc1bb0a435e6d364997b055058e8e5c78915fe790b46`. No earlier source or aggregate was edited.

This is a local topological retraction with exact port compatibility. It does not assert a global framing comparison or identify a rounded four-manifold handle pair.
