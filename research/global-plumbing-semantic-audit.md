# Independent semantic audit of global plumbing and its outer collar

Date: 2026-10-15 UTC. Verdict: **pass for the precise compact Hausdorff quotient, marked embeddings, and outer product-collar statements. No blocking semantic issue was found.** This verdict does not recognize the quotient as a four-manifold, a zero-framed kinky handle, or a Casson handle.

## Frozen sources and independence

The author confirmed these final hashes, which I checked before and after independent verification:

| Source | SHA256 |
| --- | --- |
| `formal435/Poincare4D/GlobalSelfPlumbing.lean` | `039f61af984a68891184bae6e1f515849907ffe84e97b02307f2895a3521a0d2` |
| `formal435/Poincare4D/GlobalPlumbingCollar.lean` | `c2df7b6c02150d9ab7c79190e7dd2827d3531532240157fcc6c77e6fcc59aa29` |

I read both complete modules, the signed closed-port construction in `KinkyPlumbing.lean`, and the actual quotient separation proof in the reference `Manifold/Attachment/AdjunctionSeparation.lean`. I authored neither reviewed module and changed no source. This was a fresh source-based review, not a repetition of the author's claim that the files build. It does not independently establish equivalence with every literature convention for self-plumbing or kinky handles.

## The two ports belong to one actual outside piece

The outside base is the literal subset of `ℂ`

```text
P = closedBall(0,3) \ (ball(+1,1/4) ∪ ball(-1,1/4)),
Outside = P × closedBall(0,1/8).
```

`Ports = Bool × (sphere(0,1/4) × closedBall(0,1/8))`. Both Boolean branches of `outsidePorts` have this **same** codomain `Outside`; they send `(z,v)` to `(+1+z,v)` and `(-1+z,v)`. No second unrelated outside copy is used for the other port. The two families are glued simultaneously in the one actual adjunction

`Space negative = AdjunctionSpace (localPorts negative) outsidePorts`.

`innerPort_mem_outsideBase` proves that the boundary points belong to `P`, including avoidance of the other removed open disk. The exact center distance is 2 and the two radius-1/4 circles are disjoint; `inner_centers_injective` and `injective_outsidePorts` use the strict numerical margin. Thus the combined two-port map is injective and, by compactness into a Hausdorff product, a closed embedding. The normal coordinate is preserved exactly.

The port images are not asserted to cover the whole four-dimensional outside product. They are its two specified inner boundary solid tori. Nor does a formal path-connectedness proof of `P` appear in these modules; the accompanying scope notes acknowledge that omission. Literal use of one outside carrier is proved by the construction, whereas later arguments requiring a formal connectedness instance would still have to establish it.

## The sign actually enters the quotient and its markings

The Boolean plumbing sign is not an unused label. The local patch is the actual `ClosedPlumbing negative`, whose defining attaching map is `closedPortTransition negative`. That map applies `signedSwap negative` before forming the local adjunction quotient. `signedSwap` interchanges base and normal coordinates and, for the negative case, conjugates both complex coordinates.

The global left outer marking uses the local lower map, whose ambient realization is `(z,v)`. The global right outer marking uses the actual second-piece quotient cell map. `realization_rightOuter` proves that its ambient realization is exactly `signedSwap negative (z,v)`. These maps, including their actual signed parametrizations, are the two branches of `localPorts negative` used in the global quotient. The local model's dependence on the sign is therefore retained in both its gluing and the global seam markings.

The radius inequality `1/8 < 1/4` makes the two outer local tori disjoint: the left torus has first physical norm `1/4`, while every point of the right tube has first physical norm at most `1/8`. The combined `localPorts` map is consequently a closed embedding. The quotient coherence theorem equates each actual local-port value with its actual outside-port value. This review does not infer a global framing classification or distinct unmarked homeomorphism types for the two signs merely from the signed formulas.

## Hausdorffness and compactness are derived

The local patch's Hausdorff topology comes from the actual `closedPlumbingHomeomorph` to the closed crossing subset of `ℂ × ℂ`. Its compactness comes from the compact closed tubes and the same actual realization. `Outside` is a subspace product of ordinary Hausdorff spaces, and its base is compact because it is a closed disk minus an open union of holes.

The gluing domain `Ports` is compact. Both gluing maps are proved continuous and injective. The reference `adjunction_t2Space` applies exactly these hypotheses. Reading its proof confirms that it proves the quotient map closed by explicit saturation formulas, proves its fibers finite, and separates the compact fibers to obtain quotient Hausdorffness. It does not assume `T2Space (Space negative)` or a manifold structure. The local and outside canonical maps are proved closed embeddings by that same actual quotient argument.

Global compactness is the image of the compact sum `LocalPatch ⊕ Outside` under the actual continuous surjective quotient map. The independent audit includes closed terms deriving the global compact and Hausdorff instances with only the Boolean parameter, so neither conclusion is smuggled in as an extra input.

## The retained outer marking is actual and untouched

The outer marking uses the original radius-three circle in `P`, with the unchanged normal disk coordinate. Its closed-embedding proof composes the explicit outside marking embedding with the proved global outside inclusion. `markingHomeomorph` is the actual embedding-to-image homeomorphism.

The radius-three outer marking is disjoint from the entire local patch image, not just from the two seams. If a local point equaled an outside marking point in the quotient, the actual cross-piece collision criterion would place that outside point on an inner port. The inner-port base norm is at most `1 + 1/4`, which contradicts outer norm 3. This rules out accidental quotient identifications of the retained mark.

## The collar contains an ambient open neighborhood

For `p=(z,v)` on the outer torus and `t∈[0,1]`, the collar is the actual map

```text
((z,v),t) ↦ outsideInclusion ((1-t/3) • z,v).
```

`norm_collarBase` proves its base norm is exactly `3-t∈[2,3]`. The points lie in the literal outside base and stay away from both inner ports. Injectivity first recovers `t` from the norm, then recovers `z` using the nonzero radial scale, and finally recovers the normal coordinate. Compactness and Hausdorffness give a closed embedding. `collar_zero` is exact agreement with the old marking; `collarHomeomorph` identifies the actual image with the product. The whole collar is disjoint from the entire local patch by the same quotient collision criterion and the numerical gap between norm at least 2 and port norm at most `1+1/4`.

Crucially, openness is not inferred from closed embeddedness. The proof defines `outerOpen = {x : Outside | 2 < norm(base x)}` and explicitly computes the **full** preimage of its global image under the quotient map:

`preimage outerNeighborhood = Sum.inr '' outerOpen`.

The local summand has empty preimage because no gluing port has base norm greater than 2. The outside summand calculation uses actual injectivity of its canonical inclusion. Since the disjoint-sum right injection is open and the quotient topology is coinduced, this exact preimage calculation proves `outerNeighborhood` open in the global quotient itself.

Every point in that open set has base norm `n∈(2,3]`. The proof constructs actual inverse collar coordinates `z=(3/n)•base` and `t=3-n`, verifies their sphere and interval memberships, and checks the scalar identity giving the original point. The denominator is nonzero because `n>2`. Thus the open neighborhood lies in the collar range, and every outer-marking point belongs to that neighborhood.

The precise final statement is

`range outerMark ⊆ interior (range collar)`

with interior taken in the actual global quotient. It does **not** say that `markedRegion = range outerMark` itself has nonempty interior. The neighborhood is relative to the raw space, so its containment of the time-zero outer boundary and the normal disk boundary is consistent with the collar's product coordinates.

## Remaining scope and independent verification

The reviewed conclusions are a concrete compact Hausdorff marked quotient and an actual outer product collar. They do not supply a seam atlas, a rounded four-manifold boundary, the `S¹×D³` normal form, a global immersed core parametrization, or a comparison with the separate polynomial-core/finite-core-tower constructions. In particular, no proved identification transfers those separate core homotopy or generator results to this global plumbing space. Retaining product coordinates on an outer solid torus does not by itself establish the literature's global zero-framing condition. No such absent conclusion is a field in the reviewed construction, and none follows here merely from compactness, Hausdorffness, or the outer collar.

I independently ran Lean 4.35.0-rc3 on each frozen source file directly; both exited 0 with no output, warnings, or errors. An independent build of `Poincare4D.GlobalPlumbingCollar`, including its global-plumbing dependency, also exited 0 without warnings. A separate audit checked 20 selected meaningful endpoint declarations and the two actual global compact/Hausdorff instance derivations. All 22 checks used only `propext`, `Classical.choice`, and `Quot.sound`, with no `sorryAx` or extra axiom. The author's earlier exhaustive declaration audits remain separately available; this peer review did not repeat all of them.

The independent commands, logs, selected names, and hashes are in `research/global_plumbing_semantic/verification.json`, `self-kernel.log`, `collar-kernel.log`, `build.log`, `axioms.log`, and `AxiomAudit.lean`. Both reviewed files and the two recorded source dependencies remained unchanged during checking and at report completion. No Lean source change or mathematical repair is requested by this audit.
