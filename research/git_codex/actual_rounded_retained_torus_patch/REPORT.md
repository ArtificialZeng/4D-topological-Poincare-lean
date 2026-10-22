# Original rounded compression: retained torus and native cylinder

Status: **PROVED** for the exact scope below. The original `RetainedTorusTarget.lean` is byte-identical to preparation commit `ab5831b40a87dd263d17a211e9fca103f3d68e0e`. The earlier TARGET_FREEZE/PREPARATION records deliberately preserve their historical pre-proof status; this report, Main, literal consumers and final verification record the newly proved result.

## Actual output

Import `RetainedMain`. Namespace `Poincare4D.ActualRoundedRetainedTorus`:

- `originalRetainedTorusTarget_holds`: from the original `T`, `NoTerminalVertices T`, actual level-one vertex, original marked-chart index, rotation `β`, and `0 < δ < π`, construct the SAME original rounded smooth immersed sphere in `ieSet T v`, with its actual clock `θ`. For every `2δ < t < 2π−2δ` and original first circle point `u`, there is exactly one original sphere point satisfying **all three** central-cylinder conditions `|sh p| < a`, `cylDir p = u`, `θ(sh p) = t`. Its sphere image is exactly the original `ieMarkedChart ((u:ℂ), (β:ℂ)*phase t)`.
- `originalParametrizedPatchTarget_holds`: construct the SAME original type of rounded sphere and retain an equation on the **entire open source cylinder**. For every proof `hlt : a < 1`, the literal `P := cylinderPoint a hlt` is native C∞, an embedding, and a native local diffeomorphism at every point. For every `(u,h)` in `Circle × Ioo(-a,a)`, `σ(P(u,h)) = ieMarkedChart ((u:ℂ), (β:ℂ)*phase(θ h))`.

The source points are the literal old sphere vectors

`(sqrt(1−h²)*Re u, sqrt(1−h²)*Im u, h)`.

No alternative sphere or invented globally invertible angular coordinate is substituted. The original physical 4D level retains its actual halfspace model; no `Boundaryless` premise is added to it.

Import `RetainedPhase` for the optional genuine native angular supplier:

- `nativeCircleClockTarget_holds`, `circleClock_smooth`, `circleClock_rank`, `circleClock_local_diffeomorph` concern exactly `circleClock β θ h := β * Circle.exp (θ h)` in the native one-dimensional circle manifold. They produce local smooth inverses where the actual scalar `deriv θ h` is nonzero. They do not assert a global circle-angle inverse.

## Actual proof, not an assumed coordinate family

`RetainedClock` proves strict monotonicity of the produced clock by its positive derivative and uses the real intermediate value theorem to obtain the unique trimmed height. Its scalar local inverse is obtained from the actual derivative continuous-linear equivalence and the existing native inverse function theorem.

`RetainedCoverage` reuses the original `CompressionSphere.cylinder_injective` to pass from height/direction equality to equality of the original sphere point; it does not redo or promote old C0 coverage. The exact σ formula comes from the already-proved rounded sphere's full central marking.

`RetainedLocalChart` uses the actual native derivative of P, equality of the two genuine tangent dimensions, and the already-compiled inverse function theorem. The C2 source-only producer is explicitly discharged in `RetainedMain`; it is **not an original caller premise** in either final target.

`RetainedPhase` computes the real ambient derivative as a nonzero complex multiple, uses the actual manifold chain rule through the circle inclusion, and then uses dimension-one native IFT. Native tangent-space identifications are retained as their genuine continuous-linear maps.

## Suppliers and boundary of this assembly

1. Full rounded compression sphere: own sealed supplier `b3f30fd21f631a52dc4ba1bc7a60033318aab777`, import `RoundedCompressionMain`. Its original T/ieSet/chart/cap/profiles construction supplies θ and σ internally.
2. Original source cylinder: C2 scope `actual_retained_cylinder_geometry`, import `NativeRetainedCylinderMain`, proof `Poincare4D.ActualRetainedCylinderGeometry.nativeRetainedCylinderTarget_holds`. At this sealing time it is an **actual author-compiled candidate**, Main001/raw consumer001 and ALL46 gate001 have exit 0. Its successful source/object/receipt hashes and first-resolution path are bound in SOURCE_PINS. Host SHA is not fabricated while the parent finishes administrative sealing.

The prior preparation inventory's environment refers to the preserved hash-named archive. The current environment adds only C2's read-only successful object prefix; earlier receipts remain tied to their own exact archived environments. No dependency was rebuilt.

## Official kernel and safety evidence

- Official Lean **4.35.0**.
- `RetainedMain-001`: both original full targets pass; `#print axioms` is exactly `propext`, `Classical.choice`, `Quot.sound`.
- `RetainedConsumer-001`: all three full raw quantifier bodies are copied literally from their frozen target definitions and compile. These are not merely target aliases.
- `RetainedAudit-001`: **48 declarations / 9 mathematical modules**, including **16 generated / 0 private**. Module-origin enumeration covers every owned declaration without exclusion. Each axiom dependency is within the standard-three allowlist; owned axioms, unsafe, partial and `implementedBy` declarations are rejected.
- **4 accepted warnings**, all local `letI` style warnings (2 in Coverage, 2 in LocalChart).
- **16 compiler attempts**, 10 successes, **6 failures preserved**, no watchdog kill. Failed attempts were elaboration/API/module-availability repairs. The unavailable `ImmersionInterior` object was not rebuilt: the actual derivative equivalence plus existing IFT gave the required local chart directly.
- Live 240-second / 5-GiB watchdog retained. The successful audit's actual receipt records its RSS and elapsed interval.

`environment/finalize.py` validates exact current source/object/receipt/log/archive bindings, first object resolution, original target hash, and literal consumer body equality. `HOST_COMMIT_FILES.txt`/READY manifest exclude objects and caches and preserve every failed source snapshot/log/receipt.

## Honest remaining geometry

Central uniqueness is **not** uniqueness among all sphere points with the same ambient image. It includes the central-height and actual-clock restrictions. It cannot rule out an outer cap hitting the same point. The full supplied sphere is immersed, not embedded; cap interiors may coincide (the supplier's two pole images coincide at d(0)). Nothing here makes that sphere self-transverse or supplies a geometric dual.

A genuine next consumer can use the entire native cylinder equation and the actual angular local inverse to transfer a *specified original transverse torus/surface meeting*. It must separately account for the cap/surface intersections and their signs/Whitney loops. Those incidence data, embedded Whitney disks, framing, DET, Casson standardness and the full Poincaré theorem are not proved by this packet.

For the trimmed inequality to describe a nonempty angular interval one may choose, for example, δ=π/4. The target does not assert that interval is nonempty for every allowed δ.
