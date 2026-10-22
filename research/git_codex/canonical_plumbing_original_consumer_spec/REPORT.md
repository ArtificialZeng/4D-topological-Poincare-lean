# Exact original regular-level canonical-plumbing consumer

This is a **bounded specification**, not a new proof or review of root WIP. No compiler was run. The complete proposed Lean target is in `TARGET_PROPOSAL.lean.txt`; it copies the canonical target's entire output tail literally and specializes only X to the same actual `FullLevel U R.function c`, removing explicit oX.

## Binder/instance order that matters

1. Keep the original smooth puncture type `P₀`, actual cap U, existing `OriginalRealization U`, actual selected value c and genuine three-stratum `RegularAt ... c` as inputs.
2. Define hrI/hrB/hrT exactly as `actual_original_orientation_from_realization` does.
3. Install **the same** `actualFullLevelSmoothChartedSpace ...` and its existing `actualFullLevel_isManifold ...` as lets **before** quantifying d/hd/P/G. Their native smoothness and jet fields then refer to that precise level atlas. Introducing d/hd/G first against an unrelated atlas would be wrong.
4. The packet variable P is the isolated-double-point packet; `P₀` names the puncture to avoid accidental shadowing.
5. The explicit compact/contractible source S is still the source of the generic immersed disk; no new contractibility assumption on the level, W or original compact four-manifold is introduced.

## Exact existing producer call for the core author

After installing the two identical level instances, use

```lean
have ho := ActualRegularLevelOrientation.actual_original_orientation_from_realization U R c hr
-- Its let-bound atlas/IsManifold are definitionally the ones installed above.
-- JFour is the same native 4-dimensional half-space model; if elaboration needs
-- it, `change Nonempty (DifferentialGeometry.ManifoldOrientation JFour
--   (FullLevel U R.function c) 4) at ho` only exposes that model alias.
obtain ⟨oX⟩ := ho
-- Then instantiate the actual canonical producer (once root's core is proved):
exact actualCanonicalPlumbingRealizationTarget_holds
  (FullLevel U R.function c) d hd S hS P G oX
```

This is an application sketch, not a claimed compiled replacement proof. The precise root theorem name may be adjusted to the final producer's export; the frozen target name is `actualCanonicalPlumbingRealizationTarget`.

`actual_original_orientation_from_realization` internally constructs `P₀ ≃ₕ W` from the original bottom retraction/deformation, transfers known simple connectivity of **target W to source P₀**, produces a P₀ orientation, and uses the original Morse sublevel data and same regular level. It does not require simple connectivity of the level or contractibility of the original compact M. No separate hsub, normal field or desired orientation premise should be added.

## Exact retained output and limits

The proposal retains the same positive ε/N/Z, actual G′, literal `G′.H = finalMap Z`, the new free-map equality, exact intersections/minimum radii/source-room marking, both canonical jet-change identities, signedSwap transition, entire original frontier equality and realized-cut output for every positive requested radius. It does not identify arbitrary S with a disk, construct the original realization/regular value, prove prescribed framing zero or complete DET/cancellation/Poincare.

Read set was exactly the current `CanonicalPlumbingTarget.lean`, the sealed `RegularLevelOrientationOriginal.lean`, and the latter's named baseline/regularity-consumer definitions in `RegularLevelOrientationConsumers.lean`. No root source or other author's source was edited. SOURCE_NOTES.json pins the bytes read; root WIP may legitimately advance after these pins.
