# Independent review: actual reduction from solid-torus traces to circle traces

Verdict: **PASS**, no defect or source repair found. Root independently read both entire proof sources, all 49 public declaration contracts and bodies. Author: supported_avoidance. No frozen proof or delivered ZIP was changed.

| Source | SHA256 | Public declarations |
|---|---|---:|
| `TraceSpanReduction.lean` | `50a01aafc8e067c59835e52d60a65c186400250cc52524557562467f6a45d531` | 25 |
| `FiniteTraceCircleReduction.lean` | `454751865f317cc5556eedcd6377f18fbab5334cd2e408bb91ddff007ed71174` | 24 |

## Generic quotient construction

`cylinderMap` descends the actual trace map times the unchanged interval parameter, with the original child coordinate unchanged. Its time-zero seam is proved using the strict child-leg equality. `map` then descends that map and the unchanged parent through the second actual quotient. Its time-one seam uses the strict parent-leg equality, including the reverse relation generator. The resulting continuous maps have exact child, parent, and cylinder-representative formulas; no ordinary-pushout homotopy-invariance assertion is assumed.

`map_roundtrip` checks every representative of both quotients. Applied to the actual projection/section pair, the smaller trace Span has a strictly identity round trip. This uses the explicitly supplied `q ∘ s = id` in the correct direction; it does not assume `s ∘ q = id` on the larger trace.

For the other composite the data is a genuine jointly continuous homotopy `id ~ s ∘ q`, with the precise fiber condition `q(H(t,a)) = q(a)`. `productHomotopy` keeps cylinder time while moving only the trace point. That fiber condition proves both time-zero child seam and time-one parent seam at every deformation parameter. `ParametricAdjunction.desc` performs two genuine joint product/quotient descents. Thus `deformationMap` is jointly continuous, not merely a collection of continuous time slices.

`deformation_zero` and `deformation_one` check all representatives, including both original spaces. `deformation` is an actual `HomotopyRel` fixing the entire original child and parent images. `spanEquiv.left_inv` reverses this deformation in the direction required by `HomotopyEquiv`; its right inverse uses the strict round-trip identity. No cofibration, embedding, desired Span equivalence, or extension property is assumed as an extra field.

## Actual finite trace application

`CircleTrace n` retains a separate circle for every actual finite index. `circleProjection` reads the actual outer-circle coordinate and forgets only the normal disk. `zeroSection` uses its genuine inverse and the actual zero normal point. Their section identity follows from that homeomorphism, including the empty-index case.

`radialTraceHomotopy` is the existing real normal-disk contraction assembled over the discrete Sigma family with the genuine product/Sigma homeomorphism. It acts on the entire closed solid torus and preserves every base-angle and index. It therefore preserves `circleProjection` exactly and fixes every zero-section point. It does not collapse the whole disconnected trace or child family to one point.

`circleChild` is constant only within each child's trace circle and retains the whole corresponding child space in the Span. `circleParent` is the specified actual positive pinched-circle map. The two pullback equalities are strict, not just up to homotopy. This instantiates the generic construction on precisely the previously normalized solid-trace model.

The final `spanEquiv` and reverse map retain original children and parent exactly. Their cylinder formulas replace the trace by the actual projection or zero section without changing cylinder time. `radialDeformation_product` proves that same time preservation throughout the whole descended homotopy. All finite counts, including zero and zero-kink child blocks, are allowed.

## Independent fresh kernel verification

Official Lean 4.35.0, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. This review rebuilt both raw dependencies (`FiniteChildTraceHomotopy`, `FiniteParentTraceHomotopy`) and both complete new sources into its own objects, then queried all 49 public declarations through those objects. Every complete-source log is empty; all five stages exit 0 with no warnings. No author objects were used.

Only `propext`, `Classical.choice`, and `Quot.sound` occur. All four freshly compiled sources passed the forbidden-token scan. The actual recursive import-header closure has 5167 sources; 5208 complete source/configuration/provenance hashes match before and after. New sources and raw dependencies match their freezes and the author's final PASS evidence. The explicit closure check also excludes accidental imports of canonical copies of the two raw dependency namespaces.

Replay: `python3 research/finite_trace_circle_reduction_peer_review/verify.py`. Full evidence, declarations, commands, environment, logs, before/after source hashes and fresh object hashes are under `evidence/`; semantic read identities are in `semantic-read-hashes.json`.

## Scope

This batch proves a genuine circle-trace homotopy model for the already normalized finite attachment. It does not identify that model's fundamental group, prove a global branching-stage loop-generation theorem, construct an ambient Casson insertion, compare preferred framings, prove relative Casson standardness, or finish the original four-dimensional Poincare endpoint.
