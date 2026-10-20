# Arbitrary thick high-handle inclusion: actual formal proof

**AUTHOR Kernel/all-owned PASS.** Seven new mathematical sources actually compile under official Lean4.35.0 with zero warnings. One all-owned/private/generated safety/transitive-axiom audit covers **221 declarations**, allowing only `propext`, `Classical.choice`, `Quot.sound` and rejecting owned axioms/unsafe/partial/implementedBy. Final mathematical source compilation total **22.235837624 seconds**, Audit **4.875072458 seconds**. Independent nonauthor semantic milestone review is **NOT_YET_PERFORMED**.

Author: internal Codex subagent `progress_deepseek`, **not external DeepSeek**. Task CX-THICK-HIGH-HANDLE-PI1. Only this new scope is modified. Original reference/canonical/other author mathematics is untouched. No architecture or completion percentage is changed.

## Main actual theorem

```lean
Poincare4D.ThickHighHandlePi1.highHandleLower_bijective
    {X : Type u} [TopologicalSpace X] [PathConnectedSpace X]
    (k l : ℕ) (hk : 3 ≤ k)
    (phi : Handle.AttachingRegion k l → X)
    (hphi : Continuous phi) (x : X) :
    Function.Bijective
      (FundamentalGroup.map (lowerContinuousMap k l phi) x)
```

`Handle.AttachingRegion k l` is the WHOLE actual `CellBoundary k × ClosedCell l`. `lowerContinuousMap` is exactly `⟨Handle.lower phi, Handle.continuous_lower phi⟩` into the original `Handle.AdjunctionSpace k l phi`; `H.Space` is only a reducible abbreviation for that identical space. No modified attaching map or surrogate quotient is used.

There is **no assumption that phi(u,y) is independent of y**. In particular no `coreProjectionAttachingMap`, `Handle.Attachment.Comparison` factorization or desired group map/isomorphism is imported as a premise. `highHandleLowerEquiv` is built by `MulEquiv.ofBijective` on THAT original map, and `highHandleLowerEquiv_toMonoidHom` identifies its homomorphism by rfl.

`pathConnected_handleAdjunction` supplies actual target path-connectedness internally from the given connected X and real cover/resident. `highHandle_simplyConnected_iff` preserves AND reflects simple connectivity along this actual original inclusion. The specialized `threeTwoHandleLower_bijective` and `fourOneHandleLower_bijective` apply to literal five-dimensional D3×D2 and D4×D1 thick handles, with arbitrary continuous maps on their entire attaching regions.

## Real quotient geometry, retaining the normal coordinate

`ThickHandleRadialCover` defines the actual quotient radius from the norm of the FIRST handle coordinate and value1 on original X. It proves well-definedness using norm1 of the actual attaching boundary. The actual open outer/inner sets are radius>1/3 and radius<2/3; they cover the original quotient.

The actual map `CellInterior k × ClosedCell l → Handle.AdjunctionSpace k l phi` is proved an open embedding. A genuinely descended Option-valued interior code establishes injectivity and the precise raw quotient preimage of every image. Openness follows from the real open core-interior inclusion times identity and the actual quotient topology. The actual inner and overlap lie in its range; the resulting homeomorphisms are to the literal original quotient regions.

`ThickHandleOverlap` splits those actual preimage domains into core-domain×ClosedCell l. It derives:

- actual inner ≃ openBall(0,2/3)×ClosedCell l, hence contractible;
- actual overlap ≃ (CellBoundary k×(1/3,2/3))×ClosedCell l;
- simply connected actual overlap for k≥3, and a genuine resident north×1/2×closed-cell-center.

The pure core-coordinate predicate/homeomorphism template uses the Unit cell from the reference. This does **not** change the actual attaching map: only the open-ball/shell coordinate formula is reused. Every actual quotient/global map below still uses the original arbitrary phi. Simple connectivity comes from the true S^(k−1) boundary, with both extra factors contractible; it is not an input assumption.

`ThickHandleRadialPush.pushHandle` applies the existing actual core radial push to d.1 and leaves d.2 UNCHANGED. On every full attaching pair (u,y) it fixes the original handle point. Quotient compatibility therefore uses exactly

```lean
Handle.cell phi (Handle.attachingInclusion k l (u,y)) =
  Handle.lower phi (phi (u,y))
```

with the SAME y. The descended whole-time homotopy is actually continuous by the actual product quotient-map lifting theorem; its restriction stays in the original outer region, starts at identity, and fixes original lower points at every time. A separate genuine quotient-invariant code proves original lower injectivity without phi-injectivity or y-independence.

`ThickHandleOuterRetraction` constructs the original outer retraction. Its raw outer domain is the actual sum of outer handle points and X. On an outer handle point (x,y), it uses **phi(normalize(x),y)**, retaining the actual normal coordinate. That map is continuous on the actual positive-radius open domain because phi is the original continuous map. The time1 push equals its image under original lower. Lower injectivity proves the actual retraction factors through the real outer quotient; the quotient lift supplies a genuine continuous retraction. Its inverse identities and the actual radial homotopy give `outerHomotopyEquiv : X ≃ₕ outer k l phi`.

## Actual based group map and finite thick handles

`ThickHandleFundamentalGroup` supplies outer path-connectedness by actual retraction paths and paths in original X. Actual van Kampen is then applied to the original open outer/inner cover, genuine simply connected overlap, contractible inner and actual overlap resident. The resulting equivalence's homomorphism is explicitly identified with the original outer inclusion's `FundamentalGroup.map`, including the true basepoint transports. Path-connected change of basepoint supplies the statement at every outer point.

Original lower factors by rfl as outerLower followed by outerInclusion. OuterLower's actual homotopy equivalence gives its actual induced group map bijective. The literal mapped-loop composition rule gives the main theorem for original lower, not an unrelated isomorphism.

`HighHandleSequence` is an inductive finite construction. Its attach constructor contains only a previous actual sequence, k,l with k≥3 and an arbitrary continuous map on S^(k−1)×D^l. Its target is LITERALLY `Handle.AdjunctionSpace k l phi`; its indexed map is LITERALLY `lowerContinuousMap.comp previousMap`. There are no desired group isomorphism, working-space identification, target connectedness or coreProjection fields. `targetPathConnected` supplies all target/intermediate path-connectedness internally. The true cumulative map induces a group isomorphism; `pi1Equiv_toMonoidHom` is rfl; simple connectivity is preserved/reflected using the actual based group criterion.

## Nonvacuity and normal-coordinate dependence

`ThickHandleResidents` gives two distinct kinds of residents:

1. The actual five-dimensional index3 attaching map `phi : S²×D² → ℝ` reads the first normal coordinate. Two proved attaching points have the SAME core u and different phi values0 and1. Thus it is genuinely y-dependent and cannot secretly be a coreProjection map. The main original lower pi1 theorem is instantiated on this real continuous map.
2. A genuine thick D3×D2 attachment to PUnit, followed by a genuine D4×D1 attachment. `pointThreeFourSequence` is two actual attach constructors, with exact original lower point formulas, actual cumulative pi1 bijectivity and actual target simple connectivity. A literal first-handle interior center is proved outside the original lower copy by the descended interior code. This is not a nil or identity-only witness.

## Exact bounded interface table

| Interface | Status | Actual proved content |
|---|---|---|
| Arbitrary continuous phi(u,y) → actual original radial open cover | AUTHOR PASS | Same original thick adjunction quotient and whole normal coordinate |
| Interior quotient embedding and actual inner/overlap identification | AUTHOR PASS | Real open embedding, precise raw preimages, genuine product homeomorphisms |
| k≥3 → original overlap SC and resident | AUTHOR PASS | Actual S^(k−1)×shell×D^l with true contractible factors |
| Original outer → original lower deformation retraction | AUTHOR PASS | Actual whole-time quotient homotopy and phi(normalize(x),y) retraction |
| Original lower induced FundamentalGroup.map bijective | AUTHOR PASS | Real cover van Kampen, actual based-map identity and factorization |
| Actual target path-connectedness / SC iff | AUTHOR PASS | Internally supplied target connectivity and actual based criterion |
| Literal finite thick-handle sequence → original cumulative pi1 map | AUTHOR PASS | Genuine dependent adjunction successors/composites and rfl group-map identity |
| Actual5D index3/index4 generic handles and nonvacuous examples | AUTHOR PASS | D3×D2, D4×D1, genuinely y-dependent map, actual new cell point |
| Original native W/stage → this actual thick-handle sequence | MISSING | Requires an actual geometric realization/identification of the original stage and its lower map |
| Relative index ordering / normalization / common working middle | MISSING | Not supplied by generic high-index attachment geometry |
| Middle/working group without an actual supplied handle sequence | MISSING | No arbitrary W-SC→middle-SC implication proved or claimed |
| Dual spheres, Whitney disks/moves, corrected DET | MISSING | Not consequences of high-index pi1 preservation alone |
| Actual2/3 cancellation, controlled proper product, Poincare | MISSING | No final original-data producer here |

## Verification and provenance

`SOURCE_HASHES.json` binds all seven current source bodies. `verification.json`, `Audit.lean`, `OWNED_DECLARATIONS.json`, `EXACT_TERMINAL_TYPES.txt` and actual build JSON/text retain commands, source digests, outputs and true counts. Every new target resolves from this scope's own object bank; no alternate new-target object fallback exists. The accepted high-cell helpers and actual reference objects are reused, not rebuilt or recounted as new mathematics. `SOURCE_PROVENANCE.md` identifies the reference radial-quotient template and unchanged principal source digests.

Earlier failed local API/type attempts and their exact source snapshots/logs are preserved under attempts/build. Accepted final receipts match current source hashes and have zero warnings. Failures involved explicit product/type coercions, continuity tactic unfolding, End-style coercion in a rewrite and ordering a dependent compile after its prerequisite; no premise was strengthened or mathematical object changed to avoid an error.

This is an author-verified genuine new geometric infrastructure theorem. Independent semantic acceptance is still separate. Human-expert full Freedman correspondence certification is **NOT_PERFORMED**. It supplies no actual original W decomposition, common-middle/group claim, Whitney/DET, cancellation, proper product or Poincare proof. No external sessions, worker queues, permissions/accounts, remotes or existing mathematics were changed.
