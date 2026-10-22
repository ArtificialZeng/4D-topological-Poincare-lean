# Whole Whitney boundary / integer criterion: independent scoped review

**Verdict: SCOPED PASS.** Reviewed author commit `91e942098a4504340a14cf39574cdd3a48e10a22`. The new bridge preserves the actual disk `B.beta`, the given source comparison `e`, and the supplied whole boundary section `theta`. It proves that this section has a continuous nowhere-zero normal-quotient extension with its exact values at every physical frontier point if and only if its actual integer obstruction is zero. No defect was found within this assembled-interface scope.

This is a semantic review of the new four-module bridge, with selected supplier interfaces inspected. It is not a repeat audit of all Whole198 / Integer170 dependencies. The reviewer authored the separate loader diagnosis, not the mathematical bridge reviewed here. No source mathematics was edited, no compilation was run, and no whole object bank was rehashed during this review. Human certification of the full original Freedman argument is **NOT_REVIEWED**.

The reviewed source directory is `/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_whole_boundary_integer/source/`. Exact absolute paths, SHA-256 values, accepted object/receipt/log bindings, and selected supplier pins are recorded in [REVIEW.json](REVIEW.json).

## Semantic findings

1. **Same disk and literal normal quotient.** `WholeBoundaryIntegerTarget.lean:36` defines `HasWholeFrontierExtension` using fibres `DiskNormalQuotient B.beta z`, continuity in the actual `NormalTotal B.beta complexLens`, nowhere-zero values, and equality with `Quotient.mk (theta.lift p)` for every `p : Frontier`. The endpoint condition is equality of the actual quotient elements, not merely homotopy or a numerical condition. The raw target at line 57 explicitly retains the original native four-manifold assumptions.

2. **Same comparison and same section.** In `WholeBoundaryIntegerCore.lean:21`, `sigma` is exactly `prescribedActualBoundarySection B e he theta`; `sigma_value` is proved by `rfl`. The integer supplier is called with this `sigma`, `B.beta`, `B.smooth`, `B.rank`, `B.interior_target`, and `sameSourceDiskHomeo e`. The inspected supplier `WholeBoundarySectionConsumers.lean:58` builds the source homeomorphism from the actual plane-coordinate homeomorphism and the given `e`; its line 86 section is the actual quotient of `theta.lift` through `circleFrontier`. No alternative disk, source comparison, or boundary section is silently selected.

3. **The entire frontier, including the vertices.** `WholeBoundaryParameter.lean:20` proves `circleFrontier_surjective`. It uses the actual `lens_frontier_iff`: a frontier point is on the lower edge `y=0` or upper edge `y=x*(1-x)`. `frontierTime p` belongs to the closed `unitInterval`, and the original `BoundaryComparison e` quantifies over that entire interval. Both `t=0` and `t=1` are therefore included. Applying `e.symm_apply_apply` and equality of the two coordinates gives the literal frontier point. The proof does not restrict to trimmed edges, remove vertices, or assume the surjectivity it needs.

4. **Exact extension equivalence.** `WholeBoundaryParameter.lean:56` keeps the same section `tau` in both directions. Forward, its frontier equality is evaluated at `circleFrontier e he u`; reverse, the proved surjectivity supplies each physical frontier point. Native quotient-total-space continuity and nonvanishing are carried unchanged. `WholeBoundaryIntegerCore.lean:31` composes this equivalence with the supplied integer extension theorem.

5. **A genuine integer, rather than a success flag.** The inspected `IntegerFramingTarget`, `ActualIntegerFraming`, and `PuncturedWinding` suppliers construct genuine linear normal coordinates, the actual punctured-plane coordinate loop of `sigma`, and an integer from a continuous lifted argument with its endpoint relation. `WholeBoundaryIntegerCore.lean:47` explicitly derives

   `HasWholeFrontierExtension B theta ↔ integerWinding D.integer.loop = 0`.

   The conversion uses `value_eq_integerWinding`. Coordinates are produced by the supplier from the disk data; neither a successful extension nor winding zero is an input. The signed integer is expressed in those coordinates. This bridge does not assert that its sign is invariant under reversal of a real trivialization; the zero/extension criterion is the accepted conclusion.

6. **Original A/D consumer and honest conditionality.** `WholeBoundaryIntegerConsumer.lean:42` starts with the original `TubeArcData A`, an actual continuous disk `D`, and its literal prescribed circle boundary equation. It calls `expanded_original_same_beta_consumer` once, retains its produced `gammaL`, `gammaR`, `E`, `W`, `e`, `F`, `N`, `B`, rich/final boundary geometry, and `TenSameBetaIdentities`. Its final implication at lines 64–66 visibly assumes

   `forwardNormalDeterminant E (endpointRoom E / 2) * forwardNormalDeterminant E (1 - endpointRoom E / 2) < 0`.

   This is literally a condition on two near-corner sample times. It is not the literal expression `delta(0) * delta(1) < 0` in this consumer, and it is not silently derived from transversality. The inspected `endpointCompatibility_iff_forward_product W` translates this genuine determinant condition to the upstream section compatibility. The consumer then produces `theta` and applies the reviewed integer bridge to the same `B/e/theta`. The generic raw bridge honestly accepts an already produced whole section; the original A/D consumer produces that section conditionally, without requiring a successful `sigma`, integer-zero certificate, or extension.

## Accepted evidence and source binding

All five selected author sources, including the audit, matched their frozen Git blobs at the author commit. For each, the accepted receipt's source-before/source-after and snapshot binding, compiled object, environment snapshot, and log hashes matched the selected current bytes. Each accepted receipt records exit 0; the inspected logs have zero warnings. This reuses actual compilation evidence; it is not a fresh compilation claim.

| Module | Accepted receipt | Source SHA-256 |
|---|---|---|
| WholeBoundaryIntegerTarget | WholeBoundaryIntegerTarget-008.json | `b091da5858878b721d86c27a59f16791c654d674197488c244ba7e6019eb9e1a` |
| WholeBoundaryParameter | WholeBoundaryParameter-001.json | `c10d3128e181b891b09f794b407b424d8fe1d6934878919ae865b05cca5e0987` |
| WholeBoundaryIntegerCore | WholeBoundaryIntegerCore-002.json | `9a54a479a1302b224fead4fbb192633b13dfc06aea31bdfeaa944c9edf09e9a3` |
| WholeBoundaryIntegerConsumer | WholeBoundaryIntegerConsumer-001.json | `afae445a97de6508694aa881e0749ddb2e16fd273906abb8b063494b5f41c52a` |
| AuditWholeBoundaryInteger | AuditWholeBoundaryInteger-001.json | `afffbd040dea614fafd4d35173a7d68c7b65a22aa8c36b75555b7717c2136aef` |

The accepted audit receipt SHA-256 is `7bf7dd4e7c82d123834a4daf3454bdd235ee1efa4f4be752075a9f285b728937`; its log SHA-256 is `f998623522f61f77d7d5de1c642a40dee7b729523d24337bc90b59118afe1ff9`. The actual log ends with `COUNT 28` and `WHOLE_BOUNDARY_INTEGER_EXACT_RAW_ALL_OWNED_STD3_SAFETY_PASS`. The gate covers 28 owned declarations in four mathematical modules, including zero private and four generated nonprivate declarations, checks exact raw and expanded-consumer types, and enforces the standard-three-axiom/safety conditions. These counts are not a claim that every transitive dependency was re-audited here.

The accepted Target008 was frozen before Parameter001 and Core002. The earlier Target001–007 attempts did not provide an accepted frozen object; loader failures and the Core001 repair attempt remain preserved. This review does not relabel those failures as successful builds.

The three named direct supplier source/object/receipt bindings were checked:

| Supplier | Accepted receipt | Receipt SHA-256 |
|---|---|---|
| C3 WholeBoundarySectionConsumers | WholeBoundarySectionConsumers-003.json | `bc744336ef27e0719d3c988539c5bba31ae205292e15f0828a4131a178d9dcaa` |
| C3 IntegerFramingConsumers | IntegerFramingConsumers-001.json | `f9c3c345678b42edc11bedd3d997ec8a79cefad7f31916ad35828e3170cfe22b` |
| Canonical sphere CrossProduct overlay | Mathlib_LinearAlgebra_CrossProduct-002.json | `b3bbef11470b46940c188c17b4c728512cc6bb07827296feb55a769fe779a225` |

The additional semantic-source pins in `REVIEW.json` identify the precise frontier, comparison, section, determinant-compatibility, integer, and winding interfaces read. They do not represent a new whole-library gate. The prior successful loader diagnostic and all four probe logs are separately sealed at commits `8daf59f569d931b62ac9acf44dd749ce2ce9e0ed` and `ea61080824705efc7db6a41bd3ca11ccb3e61ec4`.

## Remaining scope

The accepted result is the exact whole-frontier continuous nonzero quotient-section extension criterion and its conditional original A/D consumer. **The integer is not proved zero.** No global oriented/group-ring vanishing, automatic opposite signs, boundary-twist construction, prescribed smooth framing extension, embedded framed Whitney disk, Whitney move, DET, global proper product, or full Freedman theorem is certified by this review. There are no blocking defects in the reviewed bridge; those further mathematical obligations remain separate.
