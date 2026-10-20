# Original slab-ordered realization — author checkpoint

Contributor: **Codex**, not external Claude.

## Exact input and actual reconstruction

`Poincare4D.OriginalSlabOrderedRealization.exists_original_slab_ordered_realization` takes a genuine existing `OriginalRealization U`, globally injective native critical values, physical regularity of each native critical value for both complete original end functions, a boundary-regular closed window `[a,b]`, `a < b`, and the explicit normalization bound `-3 ≤ a`.

The proof internally calls the actual ordered slab cut supplier. It produces the actual new function and full `OriginalMorseData` with compact native-interior support in the **original** open slab. The fixed lower bound is proved, not copied: outside the old slab `ModifiedWithin` gives the original value `>-3`; inside, the new value stays above `a ≥ -3`.

Global native critical-value injectivity is truly derived: if the common new value is in the slab, the actual new band-injectivity theorem applies. Otherwise old/new open-band equivalence and exterior equality reduce to the old global injectivity. Every new native critical value is truly regular for the two complete physical functions: inside the slab the whole-window boundary hypotheses apply, and outside it the unchanged original critical value and original global physical regularity apply.

The new complete Morse data are then passed to `exists_actual_countable_decomposition_from_original_morse_data`. It constructs new Morse inputs `A`, controlled compact exhaustion `Q`, new literal source colimit and its actual realization `E`, original homotopy/exhaustion controls, exact stage-point identities, physical-end traces and closed stage inclusions. The old function-dependent source is not reused. That newly constructed realization is refined using `refinedOriginalRealization`, which reconstructs the literal source for the genuinely refined actual chart families on this same new function.

## Output belongs to one returned realization

The SAME returned `R′` carries the derived global native-value properties, actual slab index sorting, compact native-interior support, complete old native critical-point/index preservation, true threshold cut and three-stratum regularity, canonical compact smooth four-dimensional level-with-boundary geometry, actual original stage separation/normal frames/handle collars, and all actual original buffer smooth transports.

The original complete physical functions `f₀/f₁` are unchanged, with no height translation. The original topological retractions, actual deformation maps and original controlled exhaustion are unchanged. The new source's exhaustion is separately constructed; no false equality with the old function-dependent exhaustion or colimit is asserted.

## Inhabitation and mathematical scope

The result retains the actual cut's resident construction from original low/high critical residents and a genuine original path. In the absence of that path/resident data, there is no unconditional middle-level nonemptiness claim. This is a boundary-regular compact slab; it does not sort across physical critical values, eliminate low index0/1 or high index4/5 handles, establish whole regular sphere-to-cut bands, compute the level fundamental group, supply duals or Whitney disks/moves, prove DET/cancellation/product, or prove the original Poincare theorem.

## Verification

Only the two new mathematical modules `SlabGlobalMorseProperties` and `OriginalSlabOrderedRealization` are compiled and owned-audited here; existing proved dependencies are reused. Official Lean 4.35.0, exact source hashes, successful per-source commands/logs, module-owned axiom audit and fully printed terminal types are recorded by `verification.json`, `environment.json`, `compile.py` and `build/Audit-003.log`. Author compilation is not independent mathematical acceptance or integration.
