# Transverse sphere finiteness — author-compiled packet

Task `CX-CODEX3-TRANSVERSE-SPHERE-FINITENESS`, Codex CLI3. All writes are inside this new scope. Integration context `d18e97a2b` and predecessor host commit `ec7debb99` are user-provided references; no Git was invoked. No model dispatch, push, coordination-file edits, or predecessor edits occurred.

Both authorized checkpoints are complete at author level. This is not independent review or an unconditional Poincaré/DET completion claim.

## Results

1. `strict_difference_isolates` applies Mathlib's inverse-function theorem to the **literal** map `H(x,y) = f(x) - g(y)`. An invertible strict derivative at the original coincidence pair produces an open neighbourhood containing no other coincidence. Local injectivity, isolatedness and finiteness are not premises. The frozen raw target also includes smoothness of both actual plane-sheet maps.
2. `manifold_tangent_transverse_extended_chart` derives the strict coordinate derivative from smoothness and the actual manifold derivatives. Its premise `ManifoldTangentTransverse J f g` says that `df ⊕ (-dg)` is a continuous linear equivalence into `TangentSpace J (f a)`, transporting the second derivative along the supplied equality `f a = g b`. It contains no topological conclusion.
3. This adapter works for **any four-dimensional model with corners**, including the actual level's `𝓡∂ 4`. Only the sphere source has a boundaryless model. The proof uses the genuine preferred source charts, a fixed linear change from Euclidean2 to Plane, and the genuine extended target chart. An open target chart image in ℝ⁴ is unnecessary.
4. `manifold_transverse_finite` proves finiteness of the original set `{(a,b) | f a = g b}` and of the **entire** actual intersection `range f ∩ range g`. Hausdorffness makes the coincidence subset closed; the original compact sphere product makes it compact; the IFT producer makes it discrete. The actual intersection is exactly its image under `(a,b) ↦ f a`. Injectivity is not needed for this finiteness result.
5. `manifold_transverse_clean_arcs` and the exact frozen raw targets call the immutable predecessor `cleanSphereSheetArcsTarget_holds`. Sheet injectivity is used for clean arcs. Their former finite-intersection premise is now produced from differential data.
6. `native_smooth_transverse_sphere_whitney_core` applies the result on the **literal** `FullLevel U g c` in the same original `CappedCylinder U`, using `actualFullLevelSmoothChartedSpace U g hg c hrI hrB hrT`. It outputs finite intersection, actual clean sheet arcs, the original component environment, an embedded Whitney circle and a **continuous** disk in that component under the separately named component-SC input.

The generic smooth target, its extended-chart adapter, and the actual half-space-atlas adapter are all proved. No adapter remains OPEN in this packet.

## Kernel and safety receipts

Official Lean **4.35.0 Release**, compiler commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, was executed through [environment/build.py](environment/build.py). Each build has a 240-second timeout and 8,000,000-heartbeat bound. Dependencies were reused read-only; builds were sequential.

The initial coordinate checkpoint passed **ALL7** before the global proof. The final [all-owned audit](build/AuditTransverseSphere-002.json) passed **ALL54**, over nine mathematical modules, including **10 internal/generated declarations** and zero private declarations. It checks module ownership, including generated names outside our namespace, and rejects nonstandard transitive axioms, unsafe/partial declarations, `implementedBy`, and owned axioms. Every audited declaration uses only `propext`, `Classical.choice`, and `Quot.sound`.

| Current source | Final receipt |
| --- | --- |
| TransverseCoordinateTarget | [003](build/TransverseCoordinateTarget-003.json) |
| TransverseCoordinateIsolation | [002](build/TransverseCoordinateIsolation-002.json) |
| RawCoordinateConsumer | [002](build/RawCoordinateConsumer-002.json) |
| AuditCoordinateCheckpoint | [002](build/AuditCoordinateCheckpoint-002.json) |
| TransverseSphereTarget | [003](build/TransverseSphereTarget-003.json) |
| ChartCoincidenceIsolation | [003](build/ChartCoincidenceIsolation-003.json) |
| CompactCoincidenceFiniteness | [003](build/CompactCoincidenceFiniteness-003.json) |
| SmoothTangentChartAdapter | [009](build/SmoothTangentChartAdapter-009.json) |
| TransverseSphereConsumer | [003](build/TransverseSphereConsumer-003.json) |
| RawTransverseSphereConsumer | [002](build/RawTransverseSphereConsumer-002.json) |
| AuditTransverseSphere | [002](build/AuditTransverseSphere-002.json) |

All eleven final source receipts pass with zero warnings and matching source, snapshot, log, environment and object hashes. [verification.json](verification.json) records every final receipt and all seven failed attempts. Every failure log and source snapshot remains present. The inherited environment's descriptive metadata was corrected before the final build; [environment-initial.json](environment/environment-initial.json) preserves the exact environment bytes for earlier receipts. Compiler, search path and command bounds were unchanged.

The verifier checked **68 predecessor packet files** against the existing clean-sphere-arcs manifest with no mismatches. It does not rebuild that packet. Reproduce receipt verification with `python3 research/git_codex/transverse_sphere_finiteness/environment/verify_packet.py` from the worktree root. Full source closure rebuilding and independent review are not claimed here.

## Residual scope

The packet does **not** construct the actual same-W sheet maps, prove their smoothness/injectivity/transversality from original handle/Morse data, supply two distinct intersection points, or prove simple connectivity of the actual working component. The native consumer retains the original three-stratum regularity and explicitly named component-SC hypotheses. No inference from `SC(W)` is used.

The resulting disk is continuous. Immersion, the prescribed Whitney framing, Whitney moves, DET, geometric cancellation and the final same-W product remain outside this result. Original bottom/top/modification, `reaches_bottom`, DS203 and W12 were neither duplicated nor altered.

Exact primary library and original-source references are in [SOURCE_LEDGER.md](SOURCE_LEDGER.md); hashes and resolved dependency objects are in [DEPENDENCIES.json](DEPENDENCIES.json). [PLAN.md](PLAN.md), [CHECKPOINT001.json](CHECKPOINT001.json), and [CHECKPOINT002.json](CHECKPOINT002.json) preserve the consecutive checkpoint record.
