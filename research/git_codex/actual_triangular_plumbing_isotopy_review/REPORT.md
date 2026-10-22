# Actual signed triangular plumbing isotopy: independent milestone review

**SCOPED PASS.** Reviewed author commit `46b836623251d07cf116d20e800755510e67fa53` in `/Users/zeng/Lean4D-worktrees/codex-4`. Both frozen raw targets and the literal same-G representative consumer are proved with the stated mathematical meaning. No concrete defect was found in this bounded review. The accepted result is a global real-linear coordinate normalization and signed transition family; it does not provide spatial compact support or relative original port/collar matching.

All 12 new proof modules were read, together with the final audit and the selected original supplier definitions. The 16 accepted module/gate receipts and three named supplier bindings were checked against current selected bytes and the author commit. No compiler was invoked, no mathematical source was edited, and neither the predecessor's 109 entries nor a whole dependency bank was rehashed. This is an independent semantic review of the new assembled milestone, not a claim of full original-Freedman certification.

The source references below are relative to `research/git_codex/actual_triangular_plumbing_isotopy/source/` at that author commit. Exact absolute paths and SHA-256 source/object/receipt/log/snapshot/environment pins are in [SELECTED_BINDINGS.json](SELECTED_BINDINGS.json).

## Frozen contract and original data

`TriangularIsotopyTarget.lean:20` universally quantifies over the original C1 `TriangularChange`. Its actual supplier record has arbitrary `A : ℂ →L[ℝ] ℂ`, arbitrary invertible **real** `B : ℂ ≃L[ℝ] ℂ`, the original `Lambda`, and the formula `Lambda(u,w)=(u+A w,B w)`. There is no hidden complex-linearity, determinant-positivity, path-success or isotopy-success premise. The literal `normalDet` is `LinearMap.det C.B.toLinearEquiv.toLinearMap`, and `reflection` selects the identity for positive determinant and complex conjugation otherwise.

The raw target asks for a family of actual continuous linear equivalences with jointly real-smooth evaluation and inverse, equality with the original Lambda for every `t ≤ 0`, stationarity for every `t ≥ 1`, pointwise fixation of every original source-axis point `(u,0)`, and the exact terminal normal reflection. It also retains the explicit decaying original shear and normal factor. The second target at line 38 independently quantifies over arbitrary left and right changes; neither equal signs nor opposite signs are assumed.

The frozen target hash is `9e644fb5b8e86dfeb37b11bc468e4083fc5452732741ea888c7fcf1e9dc7de29`. Its successful Target001 receipt predates every core attempt. The target bytes remain unchanged in the accepted sources and author Git blob. Both raw expanded consumers literally repeat the corresponding frozen propositions, and the same-G expanded body is exactly their substitution by the original two G-jet changes; these comparisons were independently checked as text as well as read in source and accepted kernel output.

## Mathematical checks

1. **The actual determinant and both signs.** `ActualDeterminant.lean:15` uses the ordered real basis `(1,I)` and `Matrix.det_fin_two` to prove the full expression

   `det B = Re(B 1) * Im(B I) - Re(B I) * Im(B 1)`.

   Nonvanishing follows from the actual equivalence B. `ActualQR.lean:10` sets `a=‖B 1‖`, `r=exp(arg(B 1)*I)`, `q=B I/r`, `s=Re q`, and `τ=Im q`. The proof establishes `a>0`, unit norm of r, both original-column identities, and at line 40 the exact relation `normalDet C = a*τ`. Therefore the sign of τ equals the sign of the actual original determinant. No freely chosen orientation flag is substituted.

2. **Nondegeneracy for every real time.** With `χ=Real.smoothTransition t`, `NormalPath.lean:11` defines

   `a_t=(1-χ)a+χ`, `s_t=(1-χ)s`, `τ_t=(1-χ)τ+χ ε`, `r_t=exp(((1-χ)arg(B 1))*I)`,

   where `ε=1` for positive determinant and `ε=-1` otherwise. The cutoff lies in `[0,1]` for every real t. The proof gives `a_t>0`; for positive determinant τ blends with +1, and for negative determinant it blends with −1. Thus `τ_t≠0` in both cases, including all times outside `[0,1]`. The complex exponential never vanishes. There is no singular intermediate matrix hidden by an endpoint-only argument.

3. **Explicit inverse and genuine joint smoothness.** `NormalPlaneEquiv.lean:10` constructs the real-linear map

   `w ↦ r_t * ((a_t Re(w)+s_t Im(w)) + (τ_t Im(w))*I)`.

   Its inverse, with `z'=z/r_t`, is `y=Im(z')/τ_t`, `x=(Re(z')−s_t*y)/a_t`, then `x+y*I`. Both inverse identities are proved before constructing the continuous linear equivalence. Line 59 proves smooth evaluation and inverse jointly in time and point, using the actual all-time nonzero denominators. `NormalPath.lean:49` supplies the proved coefficient smoothness. The original angle is a constant **for each fixed C**; the theorem does not assert joint smoothness as C varies across an argument branch cut. That quantifier distinction is essential and is correctly preserved.

4. **Same original Lambda and exact axis fixation.** `TriangularPath.lean:11` has the true triangular inverse `(u,w) ↦ (u−A(B⁻¹w),B⁻¹w)`. Its path uses exactly `(1−χ) • C.A` and the preceding normal path. Lines 29–53 prove both joint smoothness statements by actual compositions. Line 55 recovers the given `C.Lambda`, not merely an equivalent matrix, for every `t≤0` via `C.formula` and the original-column QR identities. At `t≥1` it is `(u,reflection C w)`. The assembled raw proof at line 68 fixes `(u,0)` for all t by real linearity; it does not reparametrize the source axis.

5. **Correct signed plumbing endpoint.** `SignedPlumbingTransition.lean:13` obtains the two proved normalizations, and defines `T_t=R_t⁻¹ ∘ swap ∘ L_t`. Both directions are jointly smooth: the inverse is `L_t⁻¹ ∘ swap ∘ R_t`. At nonpositive times the equality with the original `plumbingTransition left right` is literal by the original supplier definition. At and after time one, applying the actual right reflection involution proves

   `T_1(u,w)=(reflection left w, reflection right u)`.

   This computation handles all four independent sign combinations. It neither replaces the right reflection by an unchecked convention nor silently assumes the two determinant signs agree. The transition family itself is not claimed to fix the source axis; that property belongs to L and R.

6. **The same actual G pair.** `ActualGPairConsumer.lean:16` retains native X, the same `d`, `S`, actual packet P, compatible G, and `i : P.representatives`. Its proof is the direct specialization to `(G.jets.left i).change` and `(G.jets.right i).change`. Every initial Lambda, A, B, reflection and transition in its expanded conclusion uses those exact changes. It does not choose another jet or H. It also does not claim that keeping H fixed gives time-dependent ambient matching at every intermediate t: this packet's result is the coordinate family, with geometric supported realization still separate.

## Evidence and warnings

The 16 accepted builds consist of 12 proof modules and four declaration-free audit modules. For each, current source equals the accepted source-before/source-after hash, immutable source snapshot, manifest entry and author Git blob. Object, log and archived environment hashes match the successful receipt; selected first-resolution objects in the recorded LEAN_PATH match those pins. The three original C1 suppliers `GlobalPlumbingTarget`, `GlobalPlumbingLinear`, and `GlobalPlumbingConsumers` match their actual successful source/object/receipt evidence and the frozen upstream snapshots. The review did not run the author's broad verifier because it also rehashes the predecessor.

The final actual gate is **ALL93**, with **12 proof modules, 31 internal/generated declarations and 0 private declarations**, plus four declaration-free gates. Its source inspects all owned declarations and their transitive axiom dependencies, including generated/private names, and rejects owned axioms, unsafe/partial declarations and implementation substitutions. The allowed axioms are exactly `propext`, `Classical.choice` and `Quot.sound`. The printed final types match the reviewed raw statements.

There are **15 warning occurrences across the 16 accepted logs**, not zero: ActualDeterminant has two deprecated if-lemma warnings; ActualQR has two unused-simp warnings; NormalPath has one already-closed-goal suggestion; NormalPlaneEquiv has ten tactic/style/unused-simp warnings. All four audit logs and the remaining accepted logs have zero warnings. These do not indicate an unresolved proof obligation, and no warning cleanup was performed during review.

Official Lean 4.35.0 Release is recorded by the author toolchain query and hash. The accepted wrapper uses an 8,000,000-heartbeat limit and a sampled 5-GiB RSS/240-second wall watchdog; the configuration also contains an unused `audit_timeout_seconds=900` field, while the actual wrapper reads the 240-second field for every module. The accepted maximum sampled RSS is **4,421,173,248 bytes**, and no accepted run reports a watchdog kill or timeout. These are sampled watchdog measurements, not a claim of a kernel-enforced hard memory ceiling.

The seven historical failed attempts remain preserved. The author's source-bound history records one genuine heartbeat failure in TriangularPath, then a successful typed-composition repair without raising that limit. The predecessor's 109-entry preservation record is reused, not rehashed here. Review activity was confined to its new report/evidence directory.

## Remaining mathematical obligations

Spatial compact support, realization relative to the original outer/port collars, all retained marking equations, and identification with finite signed `Space`/`outerMark` remain **OPEN**. The global linear paths proved here do not imply those geometric results; arbitrary linear normalization generally moves points far from the source axis.

No full finite standard-model recognition, Whitney framing-obstruction vanishing, embedded/framed Whitney disk, DET, geometric cancellation, same-W product or full original theorem completion is accepted by this review. Original full Freedman human-semantic certification is **NOT_REVIEWED**.

Final audit receipt SHA-256: `23c6ba797d0289240e651cab92925bd288295a67649562d6c7a179477377a4d4`. Final audit log SHA-256: `24461ceb462d7cacccc9cd5556b7817847b35613b7558e79194a8a9f47ab8a3d`. All exact selected pins are retained in `SELECTED_BINDINGS.json`.
