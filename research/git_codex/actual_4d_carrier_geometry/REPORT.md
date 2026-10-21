# Genuine local 4D cap carrier and old childD comparison

**AUTHOR official435 / ALL-owned PASS; bounded read-only semantic check PASS.** The original global design/shrinking problem remains unresolved. This package constructs real four-dimensional image carriers, retaining the free real interval; it does not call a projection an embedding.

The mathematical source files are `ActualCapCarrier.lean` and `PrototypeCarrier.lean`. Namespace: `Poincare4D.Actual4DCarrierGeometry`. Exact target and scope were frozen first in `TASK.md`; original sources stayed read-only. No fibre, nullhomotopy or quotient construction overlaps Claude's exclusive CP3 work.

## Actual original map and precise range

The domain is the entire compact four-dimensional product

```lean
CarrierParameters = Set.Icc (-2 : ℝ) 2 × Parameters
Parameters = Real.Angle × closedBall (0 : ℂ) 2
radialFactor y = (6 - (y : ℝ)) / 8
```

The internally produced `framedHandle sign` is exactly
`Classical.choose (ActualFiniteFramedAssembly.actualWholeHandleFramed sign)` from d3689ad25df8ecb85cb74b9d818c76d4b48a41e5. Thus no G, extension, carrier or shrinking map is a new theorem input. It fixes every point of the complete original `parentOuterN` solid torus, closed normal disk and rim included.

`childCollar m (y,a)` retains the original coface base and multiplies the ORIGINAL CHILD normal by `radialFactor y`. The coefficient lies in `[1/2,1]`, is strictly positive, and uniquely recovers y from the child normal norm. The actual map is literally

```lean
carrier sign k m p =
  framedHandle sign (ArbitraryTree.cap sign k m (childCollar m p))
```

`isClosedEmbedding_carrier` proves embedding and closedness on the entire closed domain. The intermediate `childCollar` is proved continuous/injective using its normal modulus and the original coface inverse; original cap and whole-handle embeddings are then composed.

The exact geometric ranges are proved, rather than supplied:

```lean
range (childCollar m) =
  {x : CompactHandle m | normalRadius / 2 ≤ ‖(x.2 : ℂ)‖}

range (carrier sign k m) =
  framedHandle sign '' (ArbitraryTree.cap sign k m ''
    {x : CompactHandle m | normalRadius / 2 ≤ ‖(x.2 : ℂ)‖})
```

The reverse annulus coverage normalizes a nonzero original normal coordinate, uses the existing actual `cofaceInv` law to recover its full coface parameter, and solves for y. No desired range equality is assumed. The normal restriction is in the **original child coordinates before cap and G**. G is not assumed to preserve parent normal coordinates.

## Exact boundary, port separation and original markings

For every original sign, port k, child count m and complete closed parameter a:

```lean
carrier sign k m (boundaryLevel, a) =
  cofaceParam n (ActualDepthDesign.stdPattern sign k a)

carrier sign k m p ∈ boundarySet n ↔ p.1 = boundaryLevel

range (carrier sign k m) ∩ boundarySet n =
  range (fun a => cofaceParam n (ActualDepthDesign.stdPattern sign k a))
```

Here `boundaryLevel=-2`, with radius factor 1. The actual `centerLevel=0` has factor 3/4 and is proved off the parent boundary. The word boundary refers to the parent's original `boundarySet`, not the carrier's entire intrinsic boundary.

The slice formula uses original `cap_cofaceParam`, the internally selected G's original coface law, and `cofaceParam_patternStd` in gauge `(true,sign)`. Boundary reflection uses the proved bidisk boundary invariance of G and the frozen exact one-cap boundary iff; no localPair normal-preservation assumption is made.

`disjoint_carriers` proves full four-dimensional range disjointness for DISTINCT ORIGINAL ports k≠l, including different child counts m,j. It uses the original cap disjointness through the same G. `carrier_ne_parentOuter` proves that every carrier point misses the ENTIRE original parent attaching torus, through original `outer_not_mem_cap` and G's complete pointwise fixing law. Child m=0 is allowed; n=0 is vacuous through k:Fin0.

## The full old real-level chart is retained

The old source uses the SAME complete interval and transverse disk, with the exact prior framing/gauge input `correctedInput (sign k) a`. `range_fullPrototypeInput` proves its range equals the ENTIRE old `solidTorus 2`. Surjectivity uses the prior right inverse; injectivity is separately proved by unit-circle multiplication cancellation and original gauge injectivity. No inference of injectivity from a right inverse is made.

`prototypeCarrier` literally uses the old `signMap (xor s true)` and old `childD (lvlC b)`. `childD_full_formula` and `prototypeCarrier_level` prove the retained level is

```lean
let w := tubeChart ((correctedInput s a).1, ((correctedInput s a).2 : ℂ))
lvlMap (lvlC b) y + (1 / 16 : ℝ) * shiftB w
```

This formula is proved for the WHOLE closed interval `[-2,2]`, via its actual `solidTorus 2` membership and original `child₀D_mem_localTube`. It is not asserted for arbitrary unbounded real y, where the original levelLift/tap must remain.

Both continuity and injection use original childD's source, `continuousOn` and `injOn`. Its exact range is

```lean
range (prototypeCarrier s b) =
  signMap (xor s true) '' (childD (lvlC b) '' solidTorus 2)
```

The final `oldChildToActual` is a genuine homeomorphism

```lean
(signMap (xor (sign k) true) '' (childD (lvlC b) '' solidTorus 2)) ≃ₜ
  range (carrier sign k m)
```

It is internally constructed from the two proved full-dimensional embeddings and exact range, not an assumed comparison. `prototypeToActual_point` proves the value at every original parameter p is exactly `carrier sign k m p`. Both inverse laws and both continuities are supplied by these homeomorphisms.

`carrier_boundary_fullPrototype` consumes 632330add's old-childD/stdPattern bridge and proves the exact boundary slice formula with the literal full-level old childD at y=-2, preserving xor sign, longitude/normal gauge, u² source twist, targetBlock and innerPhaseExtension. The previous zero-level projection is used only for its parameter formula, not as a four-dimensional embedding.

## Proved obstruction and missing actual consumer

`exists_framedCap_not_mem_carrier` explicitly constructs the image under the SAME original G/cap of a child point with zero normal. It belongs to the whole framed cap and does NOT belong to this collar. Thus the carrier is rigorously a proper subset of the whole framed cap. It cannot simply replace an entire old four-dimensional node region in a stage identity.

The comparison preserves the old INPUT real level y in the actual child normal collar parameter. The old OUTPUT real level is the nontrivial `lvlMap+shift` expression above. No equation conjugating these whole recursive child transformations or old `DesignTree.place` to actual descendants is proved. Each b is an individual local comparison: two old Bool levels are not simultaneously identified with two disjoint actual children of one port.

The next real consumer is a per-node actual carrier/stage supplier. It can directly reuse this original cap collar, its exact standard boundary trace and complete original-port separation. To invoke old `DesignTree.shrinksInside_rel_stage`, it still must construct actual parent compatibility and prove all-depth stage identities, root-plane/normal-framing correspondence, and a suitable open ambient root chart containing the whole old solid torus. A closed carrier embedding touching the original parent boundary does not itself give such an open chart extension; an appropriate ambient/relative target or a separate interior-carrier comparison must be produced. These remain output obligations, not new certificate assumptions here.

No all-depth ambient conjugacy, shrinking, nullity, intrinsic fibre contractibility, infinite limit, designΦ/gaps+, controlled reembedding, arbitrary Casson standardness or DET is claimed. No architecture/progress percentage changes.

## Reproduction and scope

- Final official Lean 4.35.0 `ActualCapCarrier-006`: exit0, empty log, 4.5951s; `PrototypeCarrier-004`: exit0, empty log, 3.5156s.
- ONE assembled `Audit-001`: exit0, 6.7963s; ALL-owned **65 = ActualCapCarrier40 + PrototypeCarrier25**, including generated/internal proof declarations. All transitive axioms are `propext`, `Classical.choice`, `Quot.sound`; owned axioms/unsafe/partial/implementedBy are rejected. Terminal full types and axioms are printed.
- Bounded first elaboration repairs and their failed source snapshots/logs remain in `build/`. No mathematical failure log is treated as a counterexample. No reference/dependency was recompiled.
- `direct-imports.json` freezes ONLY the three directly imported old mathematical sources/objects. `environment.json` records the inherited runtime and direct source commits. This is not a recursive library/source/object census or a full clean-build claim.
- Independent helper read-only check PASS on the actual collar geometry, whole old source range, real level formula, both full-dimensional image comparisons and strict whole-cap limitation. The helper did not compile, edit or use Git. Root milestone acceptance and human-expert certification are separate.
- All edits are in this new exclusive scope. Original, Claude, DeepSeek and synced sources remain unchanged; no Git mutation or session/permission change occurred. Root owns commit/integration.
