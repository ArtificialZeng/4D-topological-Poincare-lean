# Actual variable-field diagonal: final author report

## Exact result

For the same original `cap`, `P : IsolatedDoublePointPacket cap unitDisk`, `G : CompatiblePlumbingData cap unitDisk P` and `hfree : G.jets.free.H = G.H`, take any `h : ℂ → ℂ`, `z ∈ unitDisk`, `DifferentiableAt ℝ h z` and `h z = 0`. The raw output uses the literal physical map `variablePush G h u = G.H (u, h u)`. The diagonal native operator is defined from the actual manifold derivative of this physical map, transported along its proved equality with `cap z`, projected modulo the actual tangent image of `mfderiv cap z`, then read with the same `actualNormalRead G z hz`. It is not defined to be the derivative of h.

The actual operator equals `(fderiv ℝ h z).toLinearMap`. Its determinant and native sign therefore equal those of this derivative. Actual transversality, defined as surjectivity of the genuine `nativeDifference cap (variablePush G h)`, is equivalent to `det (fderiv ℝ h z).toLinearMap ≠ 0`.

No successful derivative, model matrix, room, zero-Euler or framing premise is added. The original `source_sub`, `zero` and `smooth` fields put `(z,0)` in the actual source and supply the genuine chain rule. The free-frame ambient orientation factor is not set to +1. Native sign here must not be renamed an absolute ambient-oX sign without a separate orientation comparison.

## Proof DAG

1. `normalGraph h u = (u,h u)` has the actual real derivative `id.prod (fderiv ℝ h z)`; its native manifold derivative is proved using `mfderiv_eq_fderiv`.
2. `variable_physical` uses the actual `G.zero` and the literal zero `h z = 0` to identify the pushed point with the original `cap z`.
3. `variable_ambient_derivative` applies `mfderiv_comp` in the genuine open domain of G. `native_freeJet_actual` identifies the actual full split derivative E. The resulting physical derivative is `E.comp (id.prod Dh)`.
4. `variable_native_derivative` keeps the genuine tangent transport. `native_normal_read_mk` reads the actual quotient of E(v,Dh v) as Dh v, giving `variable_diagonal_operator`.
5. `variable_native_difference` proves the actual difference operator is `E(p₁-p₂, -Dh p₂)`. Surjectivity is equivalent to surjectivity of Dh by explicit vectors, then finite-dimensional determinant theory proves the nonzero determinant criterion.
6. Main supplies both unchanged frozen raw target types. The gate verifies those exact types and actual provider presence in the real proof dependency closure.

## Verification and execution

Frozen raw: `b20a09050a6b6c7df50e0c97cedf31bbf17a2aa0`. The final five zero-warning accepted builds are Target002, Core002, Transverse001, Main001 and Audit001. Full owned accounting: ALL36/private0/generated6, actual closure35787, actual suppliers24, exact targets2. Only `propext`, `Classical.choice` and `Quot.sound` occur in the checked axioms. Owned declarations and actual proof closure reject new axioms, unsafe, partial and implementedBy substitutions.

All seven attempts are retained. Target001 failed due to a missing namespace opening for `nativeDifference`; Target002 repaired this before raw freezing. Core001 succeeded but had one Prop-valued-def style warning; Core002 changed the supplier to a theorem and is zero-warning. No timeout, RSS guard hit or guard change occurred. Official Lean4.35, 240 seconds, 8GiB RSS and 8M heartbeats remain unchanged. The successful Audit001 finished at 2026-10-31T21:46:11.822787+00:00. `VERIFICATION.json` separately verifies snapshots, logs, wrapper/environment bytes, effective first objects, both exact frozen raws and supplier pins.

## True downstream consumer and remaining work

The active `actual_same_g_variable_field_euler` author can apply these suppliers at actual diagonal zero collisions after proving the literal variable physical map is the same fieldPush used by its collision data. It must separately establish the off-diagonal eventual equality on whole source footprints, retain actual source labels and orientation factors, and connect the complete count to the prescribed Γ boundary degree. This packet supplies no global index theorem, no prescribed relative Euler identity and no zero obstruction. No claim of original theorem completion follows from compiling this packet.

This is an author-compiled candidate with a complete local gate, not an independent semantic acceptance. Root hosts proof/handoff commits; this child made no Git commit and did not alter foreign scopes.
