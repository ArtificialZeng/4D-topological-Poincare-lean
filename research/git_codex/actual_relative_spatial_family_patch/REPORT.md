# Actual relative time-dependent spatial family patch

**Author result: proved, compiled and source-bound.** The primary output is a replacement of the original `NativeComparisonTransport.SpatialFamilyField`, with every original law preserved. It agrees with a genuine local normalized field on an actual open neighborhood of the supplied compact set and equals the same old field outside the prescribed open set. Official Lean 4.35.0 and the ALL56 standard-three/safety gate pass. Independent milestone review is not claimed by this author packet.

## Exact original API and input boundary

The original `SpatialFamilyField U F working` stores a spatial field `V` with `df_t(V)=-1` on `working`, rate bounds `[-1,0]` everywhere, joint native spatial smoothness, a genuine smooth zero-time tangent lift, compact support in native `W×ℝ`, physical-end tangency, and nonzero values on `working`. It is **not** the actual suspension speed `Y` satisfying `F_t+df_t(Y)=0`. The original suspension spatial speed is `parameterDerivative nativeModel F • V`.

The existing `ActualSpatialFamilyField`, `ActualJointSuspension`, and `FullRegularNormalizedFamily` APIs were read before implementation. The already existing prescribed-local constrained-partition theorem provides matching only on a prescribed closed set intersected with its compact gluing set; it does not preserve the same old field outside a prescribed open set or give the present open-neighborhood matching. That theorem was not duplicated. The new proof reuses the existing finite-bump compact cutoff `NativeLocalRateCutoff.exists_compact_cutoff` and mathlib's actual supported-section smooth zero-extension theorem.

[The frozen target](/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_relative_spatial_family_patch/source/RelativeSpatialFamilyTarget.lean:53) takes the same actual native `F : W×ℝ→ℝ`, its original working region, and an already existing original `SpatialFamilyField`. The additional data are compact `K`, actual open `G` containing `K`, native spatial interior of every point of `G`, and a genuine time-dependent local field with joint `ContMDiffOn` regularity and `df_t(localV)=-1` on all of `G`. Its values outside `G` are arbitrary totalization values; no global regularity of that local field is assumed. There is no supplied cutoff, replacement field, matching certificate, flow, suspension, or tube comparison.

The parameter is the original real line. In particular `G` and the matching neighborhood live in native `W×ℝ` and may extend past time zero or one. The native spatial model keeps its actual boundary. There is no sigma-compactness or boundaryless-manifold input.

## Actual construction and preserved laws

[The support helper](/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_relative_spatial_family_patch/source/SupportedSpatialPatch.lean:12) first produces an open neighborhood of `K` with compact closure inside `G`, then applies the existing finite-bump cutoff to that closure. This yields an internally chosen smooth `φ∈[0,1]`, compact `tsupport φ⊆G`, and an actual open `O` containing `K` on which `φ=1`.

[The main theorem](/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_relative_spatial_family_patch/source/RelativeSpatialFamilyPatch.lean:20) defines

```text
V_new(z) = V_old(z) + φ(z) • (localV(z) − V_old(z)).
```

It passes the actual old and local zero-time lifts to the supported-section theorem on the product tangent bundle. The local difference multiplied by `φ` is globally smooth because its topological support lies inside `G`; no smooth extension across the chart boundary is assumed as input. Projection through the genuine tangent-bundle product equivalence supplies native spatial smoothness.

The fibrewise linear identity for the spatial derivative gives the required normalized rate on the original working region. On `G`, the new rate is a convex combination of the old rate in `[-1,0]` and the local rate `-1`; outside `G` the field is the old field. Thus the original global bounds survive even outside the closed working strip. Nonzero values on the strip follow again from rate `-1`.

The modification has compact support inside `tsupport φ`; the new support lies in `tsupport old.V ∪ tsupport φ`. Native spatial interior of `G` excludes both original physical ends. The new field is therefore exactly the old field on an actual product neighborhood of every point of either physical end, not merely tangent there. All original record fields, including compact uniform support, zero-time lift, tangency and nonzero laws, are filled by proofs.

## Actual suspension speed and literal original consumer

[The velocity interface](/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_relative_spatial_family_patch/source/RelativeSuspensionVelocity.lean:21) uses the actual coefficient `NativeJointSuspension.parameterDerivative nativeModel F` and defines `suspensionVelocity`. It proves joint native smoothness and a smooth zero-time lift for smooth `F`, compact support, physical-end tangency, and the genuine working-region equation

```text
parameterDerivative(F) + df_t(suspensionVelocity) = 0.
```

The scalar target tangent is identified by the canonical `NormedSpace.fromTangentSpace`, rather than by a new coordinate assumption. The inherited `parameterDerivative_hasDerivAt` identifies this coefficient with the literal derivative of `t ↦ F(x,t)`. Matching and unchanged-region laws for the actual velocity follow from the exact normalized-field equalities.

`RelativePatch.unchanged_near_ends` exports the actual product-neighborhood equality. [The consumers](/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_relative_spatial_family_patch/source/RelativeSpatialFamilyConsumer.lean:19) include an exact expanded copy of the frozen generic target and `original_normalized_family_consumer`, which consumes the unchanged `normalizedFamily A` and precisely its original strip `|normalizedFamily A z|≤2*(A.b/200)`, `z.2∈Icc 0 1`. No replacement family, rounding data, native topology or end model is introduced.

For the intended radial use, the next geometry producer must actually supply its local smooth normalized field `−R/df_t(R)` on an actual interior open set of positive radial rate. This remains a legitimate local geometric input; this packet does not assume that the complete native suspension, band flow or desired matching already exists.

## Official compiler, audit, and provenance

The accepted builds are Target002, SupportedSpatialPatch002, RelativeSpatialFamilyPatch002, RelativeSuspensionVelocity002, RelativeSpatialFamilyConsumer001 and AuditRelativeSpatialFamily001. Every accepted current source, source snapshot, object, log, environment snapshot and wrapper hash matches its receipt. The expanded target bodies agree exactly after whitespace normalization, and local import build chronology is verified.

The final gate checks **ALL56** across five mathematical modules, including 7 internal/generated declarations and zero private declarations. It collects transitive axioms for every owned module declaration using a nonexporting environment and rejects owned axioms, unsafe/partial declarations and `implementedBy` overrides. Only `propext`, `Classical.choice`, and `Quot.sound` occur. Accepted logs have zero warnings.

All 10 attempts are preserved: three unsuccessful elaboration/proof-development attempts and one superseded successful helper are excluded from the six final accepted builds. The initial target parser repair only renamed the reserved field token `matches` to `agreement`; the initial snapshot remains preserved, and the faithful target has been frozen since its first successful compilation. There were no watchdog kills, dependency rebuilds, Git operations, new models/agents, or foreign writes.

`SOURCE_PINS.json` records eight narrow source/API suppliers and their actual first-resolved inherited objects. The existing finite-bump cutoff source/object/receipt is explicitly verified against its prior sealed handoff. Other inherited sources and objects are pinned separately without inventing new source-to-object build certificates. `evidence/check_receipts.py` is a read-only verifier; `VERIFICATION.json`, `HOST_MANIFEST.json`, and `MANIFEST.json` bind the final packet.

## Scope boundary

This closes the relative **time-dependent normalized SpatialFamilyField patch** and its actual suspension-speed consequences. It does not build or select the canonical suspension `S`, prove native integral-curve/ODE identities, patch an autonomous band field `B`, prove the unconditional full tube correction, prescribed Whitney framing or DET, or complete the original Freedman theorem. Those remain with the separately assigned geometry authors. Human full-original-theorem semantic acceptance is NOT_REVIEWED.
