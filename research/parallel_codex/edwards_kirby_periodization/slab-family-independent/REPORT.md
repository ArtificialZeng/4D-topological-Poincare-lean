# Independent review — actual slab extension and supported slab family

**FINAL PASS.** Both new target sources and the accepted radial-exterior prerequisite were read in full, including private proofs, and independently rebuilt with official Lean 4.35.0. No source or author evidence was changed. No mathematical or interface blocker was found.

| Fresh module | Frozen SHA256 | Compiled declarations | Public census |
|---|---|---:|---:|
| `RadialFixedExterior` (accepted prerequisite) | `6b2f5a42328b307185dfaab4f7c7057a774fcbaf6049af1c0fcdea993d34a6bd` | 9 | 9 |
| `HandleSlabIdentityExtension` | `31273858a792aac119994c6017f96bd2d2c73e5b6b566ba51d8f1fab0bd24442` | 40 | 19 |
| `SupportedSlabFamily` | `88ade17f180a0f7de074b88fb1e859f780894064d833b97a1da150f70b255256` | 7 | 4 |

The reviewer authored none of these three modules. This is a nonauthor semantic and kernel review of the complete three-source chain, not merely of selected terminal statements.

## Proof and consumer findings

**Actual identity extension.** `identityExtension` uses the original closed slab `Slab := {x : Fin 4 → ℝ // |x 0| ≤ 1}` with native subtype topology. Inside it applies the actual given slab homeomorphism after a literal clamp of the first coordinate; outside it is identity. The inverse uses that same formula with the actual inverse slab homeomorphism. The clamp is a genuine retraction on the complete closed slab, so both inverse identities follow without an extension certificate or an invariance-of-domain assumption. The full side-fixing equation makes the two branches equal on both seams. A closed-piece continuity proof on the complete parameter-times-space proves joint continuity, and the original inverse side-fixing equation is derived from forward fixation and injectivity. Parameters need neither Hausdorffness nor compactness.

The complete exterior `|x 0| ≥ 1`, including both faces, is pointwise fixed in both directions. The original forward slab displacement bound gives the inverse bound by evaluating at the inverse image, and the exterior contributes displacement zero; nonnegativity of the same bound is derived from an actual slab point. Hence no bound on a desired extension is assumed.

**Native spatial coordinates.** `headTail` is the actual `Fin.consLinearEquiv`, with a proved product sup-norm isometry. `slabCoordinates` and `coordinateImage` use the same original `Side × R3` product/subspace topology and metric. They preserve every coordinate and the exact distance; there is no metric change or hidden norm-loss constant. The input may mix `b` and all normal coordinates. Interior preservation of the first coordinate is not assumed.

**The radial operator is the same one.** The full-space family is first rescaled by `2/3`, then passed through the existing full-dimensional radial compactification, then rescaled by `3/2`. The exact outward-invariance lemma preserves the fixed coordinate exterior under radial expansion. Positive rescaling changes its threshold from `1` to `2/3` and then back to `1`; Alexander rescaling at unit-interval time preserves it again. This is the full four-dimensional radial construction, not a transverse-only operation.

Full fixed-exterior control and injectivity prove that both the actual map and inverse preserve the closed slab. Restricting these same maps therefore gives genuine slab homeomorphisms; a slab homeomorphism is not assumed at this restriction step. The fixed set here is the two full sides at threshold **1**. The earlier collar threshold `1/2` is not substituted for an unproved fixed set of the lift.

**One same-family supported deformation.** `exists_supported_slab_family` constructs the actual restriction of `G.rescale t`, and `exists_supported_side_family` transports it using the same `slabCoordinates`. The forward and inverse maps are jointly continuous in the original parameter, time and point, including time zero. The needed Alexander displacement bound `6` is derived from support outside the norm-three ball. Every output is identity at time zero; both full sides and the complete norm-three exterior are fixed at every unit-interval time; every original identity parameter stays identity throughout.

The time-one agreement retains **both** explicit hypotheses `‖coordinateImage z‖ ≤ 3/2` and `‖coordinateImage (h p z)‖ ≤ 3/2`. The proof uses full-slab agreement of the actual identity extension to transfer the second bound to the same full-space family. It does not claim central agreement from the source norm alone. On the slab, the native sup norm is the maximum of the side and three normal coordinates, so the support statement has the literal original product/cube interpretation.

The primary image of E–K printed p.69 was inspected. It explicitly extends the bounded handle map by identity to full Euclidean space before radial expansion. The reviewed proof realizes that step and the supported Alexander restriction, with the exact concrete norm thresholds stated in Lean. It does not claim to have constructed the preceding bounded lift from the original embedding.

## Independent build and provenance

Session **69039** completed with exit code 0. Exactly three complete sources were compiled into a newly created empty object directory; all three source logs are empty, with zero warnings. Native ownership census with exporting disabled checked **all 56 compiled declarations**, including private/generated declarations; the public census is 32. Every collected transitive axiom is among `propext`, `Classical.choice`, `Quot.sound`. The checker rejects new axioms, unsafe or partial declarations, and `implemented_by` declarations.

The actual loader has **4,817 headers**, including `Init`. All three selected target objects are this review's newly compiled nonsymlink objects. Author, development and peer target-object fallback are excluded from the library path and explicitly rejected before compilation. **4,814 old canonical/package/reference/toolchain objects** were reused read-only; no research prerequisite object is reused because `RadialFixedExterior` is freshly rebuilt.

**49,486 source/object/sidecar/config/control hashes** match before and after the gate. The canonical `ParametricRadialCompactification` and `ParametricAlexander` bodies were also read: their complete source bytes match the already independently accepted source bodies. `CANONICAL_REUSE.json` records their actual canonical object/source hashes and selected paths, while `CANONICAL_PROVENANCE.json` links the identical source bodies to the prior independent receipts. Their canonical objects and the rest of the old libraries were not freshly rebuilt here; they are explicitly fixed read-only cache snapshots.

`verification-original.json` preserves the initial successful gate receipt. The copied runner had left its prerequisite metadata counter at zero; the final `verification.json` records the literal actual scope as **two new targets plus one freshly rebuilt accepted prerequisite**, with an explicit metadata-only correction. The FRESH list, source commands, all compiled ownership counts, logs, objects and before/after hash records already had the correct three-source scope and were not changed.

Evidence and reproduction inputs are all in this directory: `SOURCE_FREEZE.json`, `environment.json`, `verify.py`, `runs.json`, exact compiled/public inventories, actual/prior loader records, cache provenance and before/after hashes. The verifier deliberately requires a new empty object directory rather than silently reusing completed outputs.

## Limits of the accepted result

The actual bounded family `h : P → (Side × R3) ≃ₜ (Side × R3)`, with joint forward/inverse continuity and literal full-side fixation, remains a genuine input. It is not yet produced here from the original `Emb1` neighbourhood, product alpha-three or the relative torus lift. Thus this closes the specific `h₄ → h₄′ → full-dimensional radial compactification → Alexander → same closed slab` consumer, not the full relative E–K Lemma 4.1, global open immersion or original Poincare theorem. No canonical or frozen source was edited.
