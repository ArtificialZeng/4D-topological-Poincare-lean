# Whole-plane half-disk parameter map

2026-10-17. Author: `cell_stretching`.

**Official 4.35 author FINAL PASS:** the complete Mathlib-only source was rebuilt in a strict environment excluding all prior research/project objects. All 33 public declarations were queried; only `propext`, `Classical.choice`, `Quot.sound`; no warnings or source diagnostics. All 4,768 tracked hashes, including 4,736 actual import-header sources, remained unchanged.

Frozen source `HalfDiskParameterMap.lean`:

`67bdee89b20119fc9cbee0b97c855b89cd09b75f39309fd58c53495707d3a0ff`.

**Official 4.36.0-rc1 author FINAL PASS:** the exact same frozen source also rebuilt with zero diagnostics and all 33 queries depending only on the same standard three axioms. All 4,833 tracked hashes, including 4,801 actual import-header sources, stayed unchanged. Evidence: `parameter-map-436/verification.json`. There was no compatibility patch or source change.

Normal same-directory 4.35 object remains available. Primary version-specific fresh evidence is `parameter-map-435/verification.json` and `parameter-map-436/verification.json`. The independent 4.35 review is `parameter-peer-review/map/verification.json`; the 4.36 result is an author check and is not mislabeled an independent review.

## Fixed definitions

Namespace `Poincare4D.WhitneyBoundaryConsumer.HalfDiskParameter`:

```text
corners    = {-1,1} ⊆ ℂ
height z   = 1 − (Re z)²
rootSize z = sqrt((height z)² + (Im z)⁴)
theta z    = Real.smoothTransition(3*height z/rootSize z − 1)
radicand z = theta z*height z + (1−theta z)*(2*rootSize z)
phi z      = ⟨Re z, (Im z + sqrt(radicand z))/2⟩
vertical z = ⟨Re z, (Im z + sqrt(height z))/2⟩.
```

The formula is defined at the corners as well, using Lean's ordinary real division; no unspecified extension is chosen.

## Principal actual outputs

- `continuous_phi : Continuous phi` on the **whole** complex plane.
- `contDiffAt_phi (hz : z∉corners)` and `contDiffOn_phi : ContDiffOn ℝ ∞ phi cornersᶜ`.
- `height_pos_of_mem_closedBall hz hne : 0<height z` for a closed-unit-disk noncorner.
- `phi_eventuallyEq_vertical hz hne : phi =ᶠ[𝓝 z] vertical` on a genuine **whole-plane neighborhood**, including noncorner boundary points of the disk.
- `phi_eq_vertical_of_mem_closedBall hz : phi z=vertical z`, including both corners.

The generic scalar estimates and smoothness lemmas are explicit public declarations and are all included in the same 33-query audit.

## Proof content and limits

`rootSize=0` is proved equivalent to the two actual corners. The transition is zero when height≤0. The radicand is nonnegative everywhere, positive away from the corners, and bounded above by `2*rootSize`. This last genuine bound proves continuity at the corners by squeezing; smoothness elsewhere uses the actual positive denominators and radicands. In particular the lines Re z=±1 introduce no additional excluded points.

On the closed disk, height≥(Im z)², and at a noncorner it is strictly positive. The actual inequality `rootSize < (3/2)*height` gives a strict transition argument greater than 1. Continuity of that argument produces a genuine neighborhood on which theta is identically 1; hence the full eventual equality with the vertical formula, not merely equality within the closed disk.

No global plane homeomorphism or global immersion is asserted. Actual closed/open disk bijectivity, full boundary parameter formulas, and the derivative injection are deliberately separate consumers. The global corner-preimage condition needed for arbitrary composition is also a separate proof, not inferred from a disk-only formula. None of these subresults resolves the original four-dimensional theorem.

## Reproduction

```text
python3 research/whitney_boundary_consumer/verify_parameter_map.py --version 435
python3 research/whitney_boundary_consumer/verify_parameter_map.py --version 436
```

Each version uses its matching official toolchain and Mathlib cached objects, rebuilds the exact same source into its own empty target directory, and queries every public declaration. Historical Mathlib prerequisite objects are reused; this is not a Mathlib clean rebuild. Source/config before-after hashes, commands, logs, query names and exact versions are under `parameter-map-435/` and `parameter-map-436/` respectively.

`param-environment.json` preserves the initial direct-development environment; the actual strict gate environments are recorded separately inside those evidence directories. The previously verified `environment.json`, 25-source bundle, canonical project and reference sources were not changed.

## Modern prerequisite recovery

Both modern environment records resolve to the already fixed `research/mathlib_upstream` checkout (commit `fbc1661a327737928fe9d69b74f7deaa09eecfbc`), not another Mathlib tree. The four exact imports needed 726 missing cached files. The first public-cache attempt was stopped after bounded diagnostics and slow transfer; its log is `parameter-map-436-cache.log`. A single retry using Mathlib's documented `MATHLIB_CACHE_DEBUG_USE_LEGACY=1` Azure fallback completed all 726 downloads and decompressions with exit 0. The exact command, environment overrides, cache log and no-source-edit record are in `parameter-map-436-cache-record.json` and `parameter-map-436-cache-legacy.log`. The fresh same-source modern gate then completed successfully. No canonical, reference, or pre-existing verified environment was changed.
