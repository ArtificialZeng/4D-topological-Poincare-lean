# Stable interior capture — final author result

Two new sources, one public theorem each, are frozen after official Lean 4.35.0 fresh whole-source compilation and all-public axiom checks.

`StableInteriorCapture.exists_stable_interior_capture` is Mathlib-only. For continuous `d : ℂ → F` into a pseudometric space, closed `A`, compact `K₀ ⊆ U` with `U` open, and the actual old capture `z ∈ U → d z ∈ A → z ∈ K₀`, it constructs compact `K`, open `W`, and `η > 0` with `K₀ ⊆ interior K`, `K ⊆ W ⊆ U`. Every map `g` with `dist (g z) (d z) < η` on `U` and `EqOn g d Wᶜ` has all its `U`-hits of `A` inside `K`. No continuity of `g`, nonempty core, or desired capture of `g` is an input.

The construction takes `r = a/3` from a genuine compact-source buffer `cthickening a K₀ ⊆ U`, uses `K = cthickening r K₀`, `W = thickening (2r) K₀`, and separates the compact image of the transition annulus from the closed target. Outside `W`, exact agreement invokes the old capture. This is why a merely pointwise positive margin near the whole boundary is unnecessary.

`WhitneyFillingPosition.exists_preclearing_stable_capture` actually consumes `exists_preclearing_boundary_capture`: all original boundary-band, whole-fiber, transverse/corner and shared-curve hypotheses are retained verbatim, with only `Continuous d` added. `IsClosedMap f` proves `range f` closed. The constructed open region lies inside the strict half disk. It returns the uniform criterion for *every* interior stationary intersection of `g` to lie in `K`; exact agreement is required on `Wᶜ`, rather than on an entire previously chosen boundary collar. This result does not itself perturb the map or prove ordinary position.

## Evidence

- `stable-interior-capture-evidence/verification.json`: fresh both sources, two zero-byte source logs, all two public declarations depend only on `propext`, `Classical.choice`, `Quot.sound`.
- Generic source compiled with strictly Mathlib/package/toolchain search paths; actual consumer compiled against the recorded independently checked preclearing objects. Author same-directory outputs were excluded.
- Explicit source/object/config hashes: 24, unchanged before/after. Existing preclearing/reference/Mathlib caches are reused; this short gate is not a full recursive dependency rebuild or an independent review of our own sources.
- Source hashes:
- `research/whitney_filling_position/StableInteriorCapture.lean`: `1ebdf439ab31b4b8f43c446931a5dcc53e76829dd8683ecf9456b6ce021bff90`
- `research/whitney_filling_position/PreClearingStableCapture.lean`: `1906abdefb9ff3c93b75373d10bca62b724cf7e35addc8874ff7855a0b50bbcc`

The canonical project, reference material, original boundary capture, and all previously frozen Lean sources were left unchanged. The ten-source filling bundle is a separate author integration check maintained by the collaborator.
