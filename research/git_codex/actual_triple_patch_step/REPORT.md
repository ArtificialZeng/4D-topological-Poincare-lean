# Fixed two-bump triple-exclusion step

Namespace: `Poincare4D.ActualTriplePatchStep`.
Entry module: `TriplePatchStepConsumer`.
Main theorem: `fixedTriplePatchStepTarget_holds`.

## Exact proved contract

The unchanged preproof-frozen target takes the SAME actual current globally smooth `d : ℂ → X`, fixed genuine chart `e`, fixed smooth compactly supported bumps `ρ,η`, actual `[0,1]` bounds, disjoint supports lying in the permitted set and the current original-chart preimage, an open triple region `W`, a compact old region `L` with literal absence of current triple coincidences, an arbitrary open parameter gate `G` containing zero, and any positive parameter tolerance.

On `W`, the two fixed bumps have exactly the six plateau values `(1,0)`, `(0,1)`, `(0,0)`, and the THREE CURRENT image points lie in the fixed chart source. No current centre is assumed still to be a triple coincidence. The third source point may be protected.

The actual output is a parameter `p : Fin 2 → Ambient` inside `G`, with `‖p‖<ε`, and the SAME sum patch

`β = e.patchMap d (fun z => e(d z) - ρ z • p 0 - η z • p 1)`.

It is globally smooth, has genuine `RelativeReplacement d β U` (compact support, original source germs and actual relative homotopy), and has NO actual triple coincidence anywhere on `L ∪ W`.

`NoTriplesOn` is the literal statement `∀q∈L, ¬(d q.1=d q.2.1 ∧ d q.1=d q.2.2)`. It hides no genericity or geometric regularity certificate. The expanded raw consumer is independently compiled.

## Actual proof

- Reuse the existing actual two-parameter sum-patch family and its actual coordinate/source/target formulas. The chart and bumps are not reselected.
- `exists_old_no_triples_parameter_neighborhood` derives an OPEN parameter neighbourhood protecting the ENTIRE old compact `L`. It composes the actual joint family with all three original projections into the SAME `X³`; the triple diagonal is closed because `X` is Hausdorff. The compact open-image tube gives one genuine parameter neighbourhood. No metric on `X` is introduced.
- Intersect that derived neighbourhood with the caller's arbitrary open gate and the actual family parameter ball, then choose a positive contained parameter radius.
- Reuse `exists_small_avoiding_triple_difference`: actual Sard on the real six-dimensional original triple source against the real eight-dimensional difference parameter space. A regular value has empty preimage by the already proved dimension obstruction.
- The exact fixed plateau and coordinate identities turn any purported new triple in `W` into the forbidden difference value. The same parameter already protects `L`.
- Reuse `triple_patch_relative_replacement` for the actual compact-support germs and radial parameter homotopy.

The explicit `[0,1]` bounds match the actual global triple-cover bump data and the existing supplier. Root confirmed this exact contract. Disjoint support is retained for the global two-coordinate/sum update consumer; the local Sard argument does not need to claim it is essential to every substep.

## Collaboration boundaries and attribution

This packet adds the fixed-data/open-gate/old-compact preservation step. Existing local triple bump selection, actual sum-family construction, six-to-eight Sard theorem and relative homotopy retain their original authorship and are reused rather than re-proved.

The global author `bottom_support_hit` owns the original triple cover, genuine ordering homeomorphisms/permutation transport, finite master family, disjoint-support two-coordinate update algebra, uniform preservation of native rank/pair transversality, and final global no-triple assembly. None is duplicated here. This packet does not require per-step native-rank or pair-transversality certificates.

## Verification and limits

Official Lean 4.35.0. Frozen Target001, compact-preservation003, fixed-step002 and expanded consumer001 are actual successful source-bound compilations. The final executed all-owned audit includes private/generated constants, permits only the standard three axioms, and rejects owned axioms, unsafe/partial definitions and implemented-by substitutions. See `FINAL_VERIFICATION.json` for counts and `SUPPLIER_PINS.json` for bounded actual supplier source/object/receipt pins. Compiler failures are preserved.

No target `Boundaryless`, new axiom, `sorry`, foreign edit, Git operation, extra model call or dependency rebuild was used. Previous completed packets remain untouched.

This is a LOCAL STEP for the global triple-exclusion construction. It is not the complete global triple-free immersion theorem, Whitney framing/embedded disks, Whitney move, DET or Freedman's theorem. Human expert semantic certification remains `NOT_REVIEWED`.
