# Independent review: actual finite corrected outer marking

**FINAL PASS**, 2026-10-17 (Asia/Shanghai). No mathematical defect or requested repair was found. No author proof, canonical source, frozen dependency, or configuration was modified.

## Exact final batch

| Source | Public declarations | SHA-256 |
| --- | ---: | --- |
| `research/finite_corrected_outer_mark/FiniteCorrectedOuterMark.lean` | 27 | `8ae0493e990f10491274320f73e159c322aa349a8915bcd3420c85394d826bc9` |
| `research/finite_corrected_outer_mark/FiniteCorrectedMarkField.lean` | 4 | `e941283e22721ed29d4c50bd7632e379d45e62994ed604629e0a95931bf584b2` |

The complete final two sources were read, including every proof, and the final author PASS and source locks were checked before the independent gate. The exact actual twist, positive-rotation/native-winding calibration, free normal-map classification, finite core-complement peripheral construction and corrected-field APIs were also read. `read-source-hashes.json` records those objects. The older raw-import stage in the author directory was not used as the final object or as verification evidence.

Both new sources use canonical417 only, apart from the second source's import of the first. The peer gate compiles the first to its own fresh object and then compiles the second against that object. No author objects or raw duplicate namespaces are used. This reviewer authored some prior canonical chart-reading proofs; those are dependencies only, not new independently reviewed objects in this batch.

## Semantic findings

1. **The integer is calibrated to the actual constructed field.** `correction` is the explicit integer `(-2) * ∑ k, (if sign k then -1 else 1)`. `correction_eq_actual_normalIndex` proves it equals the genuine native normal index of the already constructed field for every nonzero complex normal parameter. It does not assume a desired framing index or a desired geometric zero longitude.
2. **Entire solid-torus coordinates are retained.** `markingTwist` is the existing actual outer-torus homeomorphism with that integer, itself obtained from the reference closed solid-torus twist through genuine disk/circle coordinates. The source proves the base coordinate is unchanged and gives the normal multiplication formula at every point of the full closed normal disk. `correctedMark_product_formula` is equality on the whole closed solid-torus parameter space, not an inference from its zero section. Composition with the actual original outer marking gives a closed embedding.
3. **Centre, range and parameter boundary are distinct statements.** The centre is fixed pointwise; the full marking image equals the original full marking image; normal norms are preserved; and the parameter solid-torus boundary and its image are preserved as sets. The last condition concerns `torusBoundary = {p | ‖p.normal‖ = normalRadius}`, the parameter two-torus. It is not asserted that the twist fixes every point of that two-torus, nor that this two-torus is the entire ambient plumbing boundary. No centre equality is used to identify a framing.
4. **Native winding orientation is actually computed.** `normalCircle` is the actual unit-phase power times the nonzero normal parameter, not a definition assigning an integer to a loop. Its normal value at source zero is proved. The positive-parameter winding theorem uses `normalWinding_rotation` and only removes its endpoint cast. The underlying canonical calculation uses the real lift `m*t` of the actual normal-angle loop, and the actual circle coordinate has the positive `exp(2*pi*t)` convention. The winding equals the displayed correction integer. Positivity is explicitly required for this calibration representative only; it is not silently imposed on the actual corrected field's arbitrary complex nonzero parameter.
5. **Actual peripheral embedding and exact marking formula.** `correctedParallel` is a real map into the complement of the entire finite core image. The imported construction proves nonzero normal parameters on the actual outer marking miss that whole image. `correctedParallel_apply` identifies it pointwise with the corrected full marking at the actual finite outer-circle coordinate. Its closed embedding comes from the unchanged injective base-circle coordinate, not from an unjustified claim that the rotating normal map is injective.
6. **The field comparison is a genuine free homotopy.** `boundaryNormal_winding_eq_correction` consumes the derived winding of the actual constructed corrected field. Equality with the calibrated positive representative yields a free homotopy through the actual punctured normal disk. The actual field value at source zero may have arbitrary phase and radius; no equality of basepoints or based homotopy is introduced. The proven peripheral construction sends the joint homotopy into the actual complement of the whole core. The terminal arbitrary-field theorem composes this with the separately proved comparison for naturally admissible finite regular zero-count fields. The reference zero count is a derived result, not an input.
7. **The zero-kink case is not discarded.** `correction_zero_kinks` gives zero and `correctedMark_zero_kinks` proves equality with the entire original marking for every parameter. The positive representative's normal map is then constant, but the peripheral curve still has its actual base-circle coordinate. All quantified statements allow `n = 0`; no nonempty-kink or nonempty-intersection hypothesis is present.

## Independent fresh verification

Command: `python3 research/finite_corrected_outer_mark_peer_review/verify.py`.

Official Lean 4.35.0, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, arm64 Apple Darwin. Both complete-source runs exited zero with empty diagnostics. The separate audit successfully queried all **31** distinct public declarations (27 + 4), using a whitespace-tolerant parser that includes same-line attributes and named definitions. Every axiom set is contained in `{propext, Classical.choice, Quot.sound}`. Forbidden-token and unresolved-import checks are empty.

The actual recursive import-header closure contains **5,514** source files. All **5,553** tracked source/configuration/freeze/checker/read-record hashes are identical before/after, and both final frozen source hashes match. Evidence is in `evidence/verification.json`, the source and audit logs, `AxiomAudit.lean`, declaration list, fresh-object environment and hashes, and the before/after source ledgers.

## Scope and limits

This proves an actual full solid-torus representative for the derived zero-count normal boundary class, its native integer calibration, and the stated one-way homotopies of actual peripheral curves inside the whole core complement. A field boundary is not asserted pointwise equal to the monomial twist. No preferred longitude, preferred framing, parent Kirby zero framing, ambient/framing isotopy, arbitrary ambient perturbation invariant, infinite Casson-handle standardness, or original four-dimensional recognition endpoint is proved by this batch.
