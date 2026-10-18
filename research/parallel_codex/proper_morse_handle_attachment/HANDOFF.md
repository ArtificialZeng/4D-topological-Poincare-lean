# Closed native handles on the actual controlled Morse layers

The three Lean sources are frozen in `source-freeze.json`. The author fresh gate is `verify.py`; its final result is `evidence/verification.json`. Development objects in `objects/` are not inputs to that gate. The only old closure is the accepted independent `proper_morse_handle_charts_peer_review` closure, selected and checked module by module.

## Exact result

`Poincare4D.ProperMorseHandleAttachment.exists_actual_controlled_slab_handles h p c hc` constructs one actual U and W from the original homotopy equivalence h and puncture p, with the explicitly compatible puncture smoothing c/hc. It preserves the full previous witness: the actual cap, contractible/SC/SCI W, both proper end retractions and end-relative proper SDRs R/S, K, the actual global proper Morse g, both end functions, and the common-regular sublevel exhaustion `(ℓ,D)` with all five StepControl requirements. It adds `HasSlabHandles U g ℓ` to that same tuple.

For every j the indexed set is exactly

`A_j = {p | ℓ j ≤ g p ∧ g p ≤ ℓ (j+1) ∧ nativeCritical g p}`.

This whole set is finite. Actual common regularity makes both inequalities strict at its points. The noncritical boundary neighborhood puts every such point in the native interior; no Boundaryless instance is introduced on W. The actual native five-dimensional normal-form producer is shrunk into the genuine open set `g ⁻¹' Ioo (ℓ j) (ℓ (j+1))`, with disjoint chart targets.

For each point p, its returned native `MorseChart D_p` gives the literal complete handle

`closedHandle D_p (u,v) = D_p.χ (modelHandleMap hk ε r (u,v))`,

where `s = min D_p.R D_p.smoothRadius`, `ε=s²/16`, `r=s/4`. Both parameters are positive and the entire model handle has Morse norm at most s/2. The map is a closed embedding for every index k, including 0 and 5, with image strictly within this actual layer band. Its ambient formula is smooth at every point of the entire closed handle. Different critical points have disjoint entire handle images.

The whole-parameter value is exactly

`g(H(u,v)) = g(p) + 1/2 * (−(2ε+r²‖v‖²)‖u‖²+r²‖v‖²)`.

The complete core `handleCore D_p u=H(u,0)` is a closed embedding with value `g(p)−ε‖u‖²`. The complete attaching region `handleAttaching D_p (a,v)=H(attachingInclusion(a,v))` is a closed embedding with constant value `g(p)−ε`, retaining every normal-disk parameter. The attaching sphere is its zero-normal slice, equal pointwise to the boundary of the same core. On the entire handle the lower-sublevel condition is equivalent to `‖u‖=1`.

## Actual native attachment consumer

`attachingToLower D` is the proved attaching map to the actual set `{x | g x≤g(p)−ε}`. `handleAdjunctionHomeomorph D hg.continuous` invokes the existing native `Handle.adjunctionHomeomorphUnionImage` theorem, producing

`Handle.AdjunctionSpace k (5−k) (attachingToLower D) ≃ₜ
 {x:W | g x≤g(p)−ε ∨ x∈range(closedHandle D)}`.

The lower and handle representatives have complete pointwise formulas (`handleAdjunctionHomeomorph_lower`, `handleAdjunctionHomeomorph_handle`). The necessary exact attaching intersection is proved from the full lower iff; no handle-attachment certificate is an input.

## Reference premises and scope

The original reference `ManifoldHandle.handleEmbedding` has Type-0 ambient binders after the already-generalized MorseChart structure. This batch does not edit that frozen 20,479-line module or port its unneeded consumers. It defines the identical literal map at Type*, reusing the original `ModelCell` norm, normal-form, injectivity, and smoothness theorems, then consumes the existing universe-polymorphic native Handle attachment theorem. Native `ClosedCell`, `StandardHandle`, `CellBoundary`, `AttachingRegion` and `attachingInclusion` are unchanged.

The reference `RelativeHandleAttachment.exists_morseHandleAdjunction_homeomorph_roundedSublevel_on_set` needs additional actual positive radii and chart bounds, and its target is a rounded modified-function sublevel. It is not an immediate theorem identifying this union with an entire higher sublevel of the unchanged g. Other flow-based cocore/sublevel consumers also need an actual complete gradient-like flow and its identities. This batch does not supply such a flow, whole-slab crossing, a handle decomposition of all W, handle exchange/cancellation, a product, or the original recognition theorem. Equal critical values are allowed: there is no unproved excellent-Morse/distinct-values condition.

Compatible puncture smoothing remains explicit and unproved from the original h,p. The original problem remains unproved.

## Completed author verification

Official Lean 4.35 gate session 72931 exited 0. All three new sources were rebuilt from absent objects; all were diagnostic-free. Compiled public inventory is exactly 23 (20/2/1), with 6 private helpers read in the source and excluded from the public count. All 23 public declarations have only `propext`, `Classical.choice`, and/or `Quot.sound`. The gate resolved 6412 actual source headers including implicit Init, reused 6409 accepted old objects, and held 56884 source/config/cache/control hashes unchanged. The old six-module Morse-chart independent closure is reused read-only, including its previously built necessary references; no old reference is claimed freshly rebuilt in this gate. This is an author integration check, not an independent review of these three sources.
