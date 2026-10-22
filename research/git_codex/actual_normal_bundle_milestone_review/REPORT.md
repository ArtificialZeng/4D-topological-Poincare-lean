# Actual normal quotient bundle — independent milestone review

**PASS for the exact bounded actual normal-quotient vector-bundle theorem.** No concrete missing premise, changed physical map, topology substitution, or circular bundle argument was found. This review is independent of C3's bundle implementation; it reuses successful Lean evidence and does not rerun Lean.

Reviewed producer: `/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/actual_normal_quotient_bundle/`. Namespace below is `Poincare4D.ActualNormalQuotientBundle`; supplier frame namespace is `Poincare4D.ActualImmersionNormalFrame`.

## Exact scope and raw theorem

`actualNormalBundleTarget_holds` in `source/NormalBundleConsumers.lean` proves the frozen `actualNormalBundleTarget` of `source/NormalBundleTarget.lean`. Raw inputs are the original globally smooth `d : ℂ → X`, compact `S : Set ℂ`, injectivity of `mfderiv IPlane JFour d z` for every `z ∈ S`, and native interiority of `d z` there. X keeps the original half-space model `EuclideanHalfSpace 4`; no global `Boundaryless X` is added.

Output is `Nonempty (ActualNormalBundle d S)`, supplying actual `FiberBundle ℂ (NormalFiber d S)` and real `VectorBundle ℝ ℂ (NormalFiber d S)` structures, quotient continuity/openness, and actual local chart derivative/inverse-lift coordinate laws. Model ℂ means real rank two; complex linearity is not asserted.

| Interface | Verdict | Actual proof / semantic evidence |
| --- | --- | --- |
| Literal native normal fibre | PASS | Supplier `DiskNormalQuotient d z` is exactly `TangentSpace JFour (d z) ⧸ (mfderiv IPlane JFour d z).range`. There is no unrelated abstract quotient. |
| Fixed actual total topology | PASS | `NativePullback` uses the pulled-back actual tangent bundle. `normalTotalTopology` in the frozen target is `TopologicalSpace.coinduced (nativeQuotient d S) inferInstance`, defined before any normal atlas. |
| Continuous, surjective, OPEN quotient | PASS | `nativeQuotient_continuous`, `nativeQuotient_surjective`, `nativeQuotient_open`. Openness is not assumed: saturation of U is exactly the union over `a : ℂ` of inverse images under the actual translations `v ↦ v + (mfderiv d z) a`. |
| Continuity of actual derivative translations | PASS | `tangentSection_continuous` uses the genuine tangent map of d and inducing pullback embedding; `continuous_bundle_translate` works in actual vector-bundle charts. Unbundled globally constant E4 coordinates are not used to fake continuity. |
| Actual local quotient CLE | PASS | `patchSplitting` is the inverse of the actual ambient-chart derivative at `d z`; `patchSplitting_tangent` proves its horizontal column is the original derivative of d. `quotientCoordinates` identifies exactly its derivative-range quotient with the vertical ℂ factor. |
| Real local total-space charts | PASS | `normalPretrivialization_continuous` descends the actual chart tangent map through the previously proved open quotient. `normalPretrivialization_symm_continuous` uses `patchNormalLift_continuous` then the actual quotient. `normalTrivialization` is therefore a genuine local homeomorphism in the frozen topology. |
| Original fibre topology retained | PASS | `normalMk_continuous` and `normalMk_isInducing` prove the actual fibre injection induces its pre-existing quotient topology, using the actual quotient CLE and local chart. |
| Literal overlap and operator continuity | PASS | `normalTrivialization_change` is `snd(F⁻¹(E(0,a)))` for the two actual inverse chart derivatives sharing the same native tangent column. `normalChange_continuousOn` proves continuous operator-valued change on overlap from real total-space charts, not a success certificate. |
| Actual bundle structures, no circular instance | PASS | `normalFiberBundle` installs actual inducing fibre maps, atlas and local covering from already established trivializations. `normalVectorBundle` installs real linearity and continuous coordinate changes; these were proved before the new normal VectorBundle instance. |
| Same d in compact raw/expanded consumer | PASS | `compact_immersion_normal_atlas` constructs actual charts from native rank/interiority for this d. `exact_compact_native_quotient_bundle_consumer` exhibits the returned B's atlas membership and finite S-cover for these same charts of d. |
| Kernel/axiom/safety evidence | PASS | Current `AuditNormalBundle-002` is official Lean 4.35.0, exit 0. Its module-origin enumeration has ALL105 across seven mathematical modules, 38 internal/generated and zero private declarations; only `propext`, `Classical.choice`, `Quot.sound`; no owned axioms, unsafe, partial or implementedBy bypass. |
| Historical supplier provenance | LIMITATION | The two old `NormalQuotientAlgebra`/`ExplicitNormalBasis` receipts lack their original object hashes. This inherited gap is explicitly preserved. Current consumed object bytes and saved supplier captures match, and all current owned axiom closures pass. No historical rebuild is claimed. |

## Why the local chart inputs are genuine producers

`immersion_chart_of_native_rank` in `actual_immersion_normal_frame/source/ActualImmersionFrame.lean` takes only d's actual native rank and actual interiority. It gets a genuine native interior chart, constructs a complementary-plane linear extension, and invokes the real tube inverse-function producer. `ImmersionTube.lean` forms `e(d(x+u)) + E(0,v)` and proves its derivative invertible. Its ambient straightening chart satisfies `chart(d(x+u)) = (u,0)` on a real open source ball. `ChartDerivativeFrame.disk_chart_derivative` differentiates that exact identity. Thus internal `ImmersionChart` premises of later helpers are discharged at the raw theorem, rather than being hidden successful atlas or framing inputs.

## Evidence binding and limits

`REVIEW.json` records exact source SHA-256 values, all nine accepted source/snapshot/receipt/log/object/environment/wrapper bindings, the ten immediate named supplier bindings and first-resolved object hashes, and the final author seal. All **268** entries of the final `MANIFEST.json` match current bytes and sizes. The frozen target hash is unchanged. CP2, not the earlier ALL88 local checkpoint, is the reviewed whole bundle result.

The accepted mathematical target/local-consumer logs contain three unused-`hz` binder warnings; the nine selected logs including Probe contain six. They are explicitly recorded, not described as zero warnings. The accepted current Main and ALL105 gate have no warning/error. Preserved failed attempts and a historical watchdog timeout are not substituted for successful receipts.

This packet does not itself provide a global normal framing. It also does not provide global native tangent representatives, the prescribed Whitney boundary/corner frame extension, relative obstruction or boundary-twist correction, embedded Whitney disks/moves, DET, a product theorem, or complete four-dimensional topological Poincare. The separately reviewed generic compact-contractible global LINEAR trivialization can be a downstream supplier; its instantiation to this actual lens bundle is not certified by this review.

No author source, architecture, Git state, permissions, compiler output or dependency object was changed. Only this independent review scope was written; no new model or rebuild was started.
