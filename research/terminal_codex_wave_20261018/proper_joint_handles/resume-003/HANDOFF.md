# Resume 003 handoff: native regular-slab field

The bounded geometric producer is proved. The actual regular-slab homeomorphism, full critical-slab crossing, Freedman product/DET, and original topological four-dimensional Poincare theorem remain incomplete. Root owns acceptance/integration. No previous completed source or evidence was edited.

## Substantive result

`Poincare4D.RegularSlabFields.exists_compact_native_regular_slab_field` in `../CompactRegularSlabField.lean` constructs `HasNativeRegularSlabField U g a b` on the literal `ProperCobordism.CappedCylinder (U : Set P)` with `CappedBoundary.cappedChartedSpace U` and native model `J = (𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)`.

For the **entire unchanged** set `g ⁻¹' Icc a b`, the output is a globally smooth section V of its native tangent bundle, with compact topological support, such that:

- `dg_z(V z) = -1` at every point of that slab, including its actual end strata;
- `-1 ≤ dg_z(V z) ≤ 0` on all of W;
- `dheight_z(V z) = 0` at every point of `range bottom ∪ range top`;
- `V z ≠ 0` at every point of the original slab.

The derivative expressions in the Lean signature use the actual `mfderiv J 𝓘(ℝ,ℝ)` and `NormedSpace.fromTangentSpace`. Height is the original `BoundaryCompatibleSeed.height U`, not an auxiliary function. No flow, product, transverse vector field, or boundaryless atlas on W is assumed.

## Exact inputs and proof

The core theorem inputs are the original smooth P and open U; original g, smooth f₀/f₁, exact end restrictions; original open NB/NT and the formulas `g=bottomForm U f₀` and `g=topForm U f₁`; an existing compact exhaustion K of W; compactness of the original closed slab; and genuine noncriticality of g, f₀, f₁ throughout their respective [a,b] preimages. K supplies sigma compactness. The core field theorem is valid for any a,b; the actual all-bands consumer fixes `a<b` as requested.

At the bottom, a normalized end field on P is produced by the existing boundaryless end theorem and lifted horizontally through the actual product/open-subtype chart. At the top the same construction uses the original open U and `g=f₁+1-t`. Each yields a native local field with zero height derivative on its whole neighborhood, not just at the center. Interior points use proved interior coordinates contained in the native interior and the existing directional-chart field theorem. The compact partition-of-unity construction keeps the normalization and the second linear equation; interior chart supports avoid the entire native boundary.

New code is in dependency order:

1. `../RegularSlabFields.lean`: zero-normal product lift, derivative and smoothness proofs, local normalized horizontal transport.
2. `../ActualRegularSlabField.lean`: actual bottom/top instantiations, including the top-U open subtype.
3. `../InteriorRegularSlabField.lean`: native interior local normalized field with neighborhood entirely in `J.interior W`.
4. `../CompactRegularSlabField.lean`: compact gluing preserving boundary tangency and the substantive actual whole-slab field theorem.
5. `../ActualRegularSlabConsumer.lean`: exact unchanged-object supplier integration.

Two existing reference sources lacked approved compiled objects and were rebuilt **unchanged** into the task-local output: `DifferentialGeometry.Topology.Manifold.InteriorCoordinates` and `DifferentialGeometry.Topology.Morse.RegularLevel.DirectionalField`. Their declarations are included in the native axiom audit. No shared native objects were written.

## Concrete consumer and preservation

`Poincare4D.RegularSlabFields.exists_actual_joint_handles_and_regular_fields` invokes the frozen `ProperJointHandles.exists_actual_joint_slab_handles` once, returns those same witnesses, and appends `HasAllNativeRegularSlabFields U g f₀ f₁`.

It retains the nonempty U and actual cap embedding/homeomorphism witnesses, original W, g, f₀/f₁, end maps/retractions R/S, K, ℓ, D, all original properness and all five step controls, native charts, finite end/interior handles, full lower-attaching equations, and joint separation. Compactness of every requested original closed g-slab is derived from the already supplied compact original sublevels and continuity; no replacement g or compact slab is introduced. The original compatible puncture smoothing c/hc remains explicit and is reused to type the native smooth tangent bundle.

Nonvacuity: none of the original nonempty cap witnesses is discarded. No claim that every arbitrary regular interval has nonempty levels is made. If any original z belongs to the requested slab, the produced field is formally proved nonzero at that very z. In particular any supplied actual a-level point remains in the original slab for a<b and cannot be hidden behind an empty or zero field construction.

## Precise remaining source-level gap

The immediate missing input is a native boundary-preserving flow producer for the now-constructed field: local integral-curve existence and uniqueness at the two actual ends, joint dependence on time and initial point, preservation of each end, and extension to all real times from compact support. The native manifold structure must stay J; giving W a boundaryless model would change the task.

The checked reference `DifferentialGeometry.Analysis.ODE.exists_uniform_localFlow_on_compact` in `Analysis/ODE/Flow/CompactSupport.lean` has `[I.Boundaryless]`; it calls `local_flow_jointSmooth_and_integralCurve`. In that file, the completeness/smooth-flow pipeline `exists_globalIntegralCurve_of_compactSupport`, `contMDiff_globalFlow_joint_of_compactSupport`, and the uniqueness-based `curveAt_add` are likewise in the boundaryless pipeline. The existing whole-slab consumers are:

- `DifferentialGeometry.Topology.Morse.levelSetCollarHomeomorph` in `Topology/Morse/RegularLevel/NoCriticalValues.lean`, which consumes a normalized compact-support field but still requires `[I.Boundaryless]` to generate the complete flow;
- `DifferentialGeometry.Topology.exists_regular_band_homeomorph` in `Topology/Morse/Strip/RegularBand.lean`, which produces the full level-preserving `(g ⁻¹' {a}) × Icc a b ≃ₜ (g ⁻¹' Icc a b)` in its boundaryless setting.

With the missing native boundary-preserving flow established, the intended forward map is `(x,t) ↦ flow (a-t) x` and the inverse is `z ↦ (flow (g z-a) z, g z)`. The proved normalization and global rate bounds supply the strip-value/staying estimates used by those existing constructions; end invariance must still be proved by the native ODE step. This is the regular-region map needed between the already separated handles in the existing same-W slab-crossing consumer. A local attachment with target lower-sublevel union one handle is not this entire-slab product and is not claimed here.

## Verification

**PASS:** nine fresh whole-source compilations (five new mathematical modules, two unchanged reference prerequisites, and two audit commands), zero warnings/errors; 26 mathematical declarations audited (24 own plus 2 reference), including 7 private and 14 internal/generated declarations. The audit command module exports zero declarations.

See `verification.json`, `source-sha256.json`, and `evidence/` for the completed fresh-build/audit result. The official Lean 4.35.0 binary is used with the recorded native path, exact frozen research prerequisites, and only a new task-local output prefix. `verify003.py` rebuilds all five new mathematical sources and both unchanged reference prerequisites from absent output objects, then audits **every** owned declaration, including private/generated ones, using native `Lean.collectAxioms`. Only `propext`, `Classical.choice`, and `Quot.sound` are allowed; unsafe or axiomatic declarations are rejected. The audit command module is separately checked to export zero declarations. Read-only source/object/configuration hashes and prior completed author files are compared before and after.

Model: gpt-6-astra. Reasoning effort: ultra. No child agents, publication, dependency/toolchain/config changes, or outside-scope writes.
