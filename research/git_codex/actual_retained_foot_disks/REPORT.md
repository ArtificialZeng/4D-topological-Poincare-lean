# Actual retained foot disks — frozen author result

Task CX-ACTUAL-RETAINED-FOOT-DISKS. Exclusive scope `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/actual_retained_foot_disks`. Author verification only; root performs commits and substantive milestone review. No Git/index/Engine operations, old-source edits, or dependency rebuilds were performed.

## Exact actual terminals

Namespace `Poincare4D.ActualRetainedFootDisks`.

`exists_original_bottom_retained_foot_disk R m T t0 ht0 hlevel hanchor htrans hV hfoot` produces

```lean
∃ B : CalibratedFootDisk T R.bottom_function (R.inputs.level m) t0 V,
  ∀ v : NormalFootBall B.radius,
    bottom (U : Set P) (B.map v) ∈ frontier (retainedSet R m)
```

`exists_original_top_retained_foot_disk` is the literal same-R, same-level result on original physical U, using `R.top_function` and `top`. The mandatory inputs are exactly original R,m, the SAME actual RegularArcTube T, t0∈Icc01, original scalar level equality, actual retained anchor, genuine nonzero derivative of the original scalar composition at t0, and any open physical V containing the SAME center. No foot disk, calibration, radius, good neighborhood, desired level set, frame, metric or frontier certificate is assumed. No global sigma-compactness or connectedness is needed for this local producer.

`CalibratedFootDisk` stores the internally produced genuine C∞ PartialDiffeomorph calibration Ψ and positive radius r≤T.radius. Its literal map is

```lean
B.map v = T.chart (B.calibration (t0, (v : Fin 3 → ℝ)))
```

Every closed normal vector lies in the true calibration source; its image lies in the SAME T.chart.source; `(Ψ(t0,v)).2=v` retains the original normal labels. Ψ(t0,0)=(t0,0), hence `CalibratedFootDisk.map_zero` is exactly T.center t0. The whole closed disk lies in V, has constant original physical height R.inputs.level m, and has a genuine `IsClosedEmbedding`. `NormalFootBall r` is the closed ball in the original finite normal model `Fin 3 → ℝ` with its existing maximum norm; it is not silently changed to an inner-product ball.

## Actual construction and retained step

`exists_calibrated_foot_disk` invokes the actual same-tube local calibration from commit2b9d41 once. Continuity of the true chart/calibration composition at (t0,0), calibration-source openness and V openness select δ>0; r=min(T.radius,δ/2) produces the whole closed ball. Continuity and compactness of that closed ball, plus actual old-chart inverse identities and exact normal labels, prove closed embedding. No desired embedding or inverse is an input.

`calibrated_disk_mem_retained` proves the necessary missing saturation step: the convex closed normal ball is preconnected; its continuous actual physical-to-ambient image lies in raw A={x|a≤g x} and contains the original retained anchor. Therefore the WHOLE image lies in the SAME ambient raw component as that anchor. `RetainedClosedComponents.component_subset_retained` puts the whole disk in the actual retained set. Only then does `original_retained_frontier_eq_level_inter R m`, with the literal bottom/top baseline identity, produce the whole frontier result. Level equality alone is never used to infer retention. No local connectedness of the raw closed tail is assumed.

## Compiled source and audit

Official tool: `/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/toolchains/lean-4.35.0-darwin_aarch64/bin/lean`. Existing dependency objects reused. Primary actual source-bound receipts:

| Module | Receipt | Actual result | Source SHA256 |
|---|---|---|---|
| CalibratedTubeFootDisk | build/CalibratedTubeFootDisk-002.json | exit0 | b3b34489de35efe6dc9ea7988fa5c681f100a2f18477d61bc0e8d45dc10bf4ee |
| ActualRetainedFootDisks | build/ActualRetainedFootDisks-002.json | exit0 | aa7350005586633306c72c871883107f629995ef0e05b9cb7dfa9c3fe0b3ed3c |
| Audit | build/Audit-001.json | exit0 ALL37 | 9c113696b9bd8427ddc3e644c8c396a829c44c019a442aef733e97d7c3af2350 |

ALL37 includes 34 declarations owned by CalibratedTubeFootDisk and 3 owned by ActualRetainedFootDisks, including generated/internal declarations; it does not mean 37 independent geometric theorems. The audit discovers all declarations by owning module and rejects nonstandard transitive axioms, owned axioms, unsafe, partial, and implementedBy declarations. Every owned declaration passed with only propext/Classical.choice/Quot.sound. Both actual original terminals also have printed transitive axiom checks. The primary math logs contain only an unused-section-variable warning and a proof-local letI style warning. Earlier failed001 logs are preserved as historical attempts; the current primary receipts above bind the final exact source. `successful-receipts.json` verifies current source/environment/log/object hashes and actual process start/finish timestamps.

Direct compiled dependencies and current source/object hashes are pinned in direct-source-bindings.json; these hashes cover only the directly relevant sources, not a library census.

## Honest boundaries and next consumer

The actual retained anchor remains a necessary true input. Earlier raw-negative excursion level endpoints alone do NOT supply it; the root auxiliary scalar/full actual retained-complement producer will supply real retained-foot instances. This task does not assert every raw level point is retained, nor complete actual outside-tail interval decomposition.

The disk uses the SAME old partial tube chart with original normal labels. Local calibration may retime the old axial coordinate; no unproved claim places its whole image inside the old closed time-[0,1] tube or inside arbitrary D. Its actual guaranteed whole image is inside the prescribed V; a caller may choose V within a desired open region.

The supplied calibration is genuinely C∞ on its true open source. No canonical smooth manifold structure on the CLOSED ball, global neat tube stitching, full relative(5,4)1-handle pair/exchange, π0 injection, physical-end component finiteness, global Whitney disk/framing, DET, cancellation, product or original Poincare completion is claimed. Root and DS workers' independent auxiliary-scalar/clock scopes were not edited.
