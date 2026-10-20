# Handoff — CL-ACTUAL-BOUNDARY-PSI, E1.3c complete: the planar pants map exists (Claude, receipt 57)

- **Proof SHA: `ce459323e`** on `agent/claude`. Parts: `0f4dbdbe3` (receipt 54), `346b52043` (receipt 55), `49b29cf4a`
  (receipt 56); parts handoff `c24e422b0`.
- File: `research/git_claude/shrinking/ActualBoundaryPsiPantsBuild.lean`, 1031 lines. Receipt
  `actual-signed-coface-build/RECEIPT-57.md`.
  - Lean 4.35.0 via `compile-small2.sh`: exit 0, empty log.
  - 134 owned declarations, 0 nonstandard.
  - `exists_pantsMap` uses only `propext`, `Classical.choice`, `Quot.sound`.
  - Both controls fail semantically.

## Result

```lean
theorem exists_pantsMap (s : Bool) : ∃ rN : Bool, Nonempty (PantsMap s rN)
```

With receipt 53 (`954ee7f2a`), the big slab map `slabPoint Λ θ q = lower (slabMap θ (Λ (levelNormal θ q)))` is
continuous and injective on the flat target slab `θ ∈ [1/4, 2π - 1/4]`, `q ∈ levelPants θ`. On the slab boundary it
equals, exactly:
- `smallSourceCoface s (π - vL θ, z)` and `smallSourceCoface s (vR θ, z)` on the two coface edges;
- `smallSourceOuter s (q, nr·e^{iθ})` on the parent rim.

## Gauge

The planar orientation step (`reflections_ne`) forces ONE gauge normal bit, `chosenRN`, for both holes. It is chosen,
not computed, so "rN = s" remains unproved and is not needed: the task statement quantifies the gauge bits
existentially, and E2 and the gluing will use the same chosen bit.

## Next in my lane (no wait)

1. **E1.4**: the slab image is exactly the tilted-slab region, and it lies in `radiusBoundary`.
2. **E2**: the window `D(8) × [-1/4, 1/4]`. The design is in the blueprint. It must use the SAME `Λ`, through its
   values at the window levels.
3. The gluing and the bijection (CP2), then ψ.

Not claimed: E1.4, E2, the gluing, ψ, CP3. No Casson/DET/HC/Poincaré claim.
