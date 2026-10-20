# Handoff — CL-ACTUAL-BOUNDARY-PSI, E1.3a: flat target levels and their explicit normalization (Claude, receipt 52)

- **Proof SHA: `5a2b04d1b`** on `agent/claude`.
  - Files: `ActualBoundaryPsiTargetLevels.lean` (211 lines) and `ActualBoundaryPsiTargetNormal.lean` (749 lines).
  - Receipt `actual-signed-coface-build/RECEIPT-52.md`: official Lean 4.35.0, both files exit 0 with empty logs; 143 owned
    declarations, `nonstandard=0`; both controls fail semantically.
  - Earlier: receipt 51 `570d8f9cf` (tilted source slab); its handoff `e55369586` holds the Brown ACK for `9f630daa`.

## Proved

- **Exact flat level slices.**
  - On each target level `θ ∈ [1/4, 2π - 1/4]` the corrected target coface (`rL = true`) consists exactly of two
    cross-section disks.
  - Arc I has longitude `π - vL θ` and centre `4·C(WI θ)`. Arc III has longitude `vR θ` and centre `-4·C(WI θ)`.
  - Both have radius `4·wtr·‖z‖`, with explicit base formulas.
  - These are precisely the meridian angles of the tilted source slab.
- **Explicit level normalization `levelNormal θ`.**
  - It is an inner rotation by `-arg(4·WI θ)`, then a `16/7`-Lipschitz rigid hole shear, then twists about `±1`.
  - It is jointly continuous, bijective, and the identity for `‖q‖ ≥ 4`.
  - It is rigid on each closed hole disk.
  - The hole normalization is level-independent: arc I goes to `1 + 4·wtr·C(conj^{rN} z)` and arc III to
    `-1 + 4·wtr·C(conj(conj^{rN} z))`. The frame `AI`, the zero-framing source twist `(a.1.toCircle)^2` and the
    connector motion are all absorbed.

## Gauge bit rN, derived on paper — not yet a Lean theorem

The slab needs one fixed planar pants homeomorphism `Λ₀`, from the reference pants to the kept source page. Its three
prescribed boundary maps must have consistent orientation:
- outer circle: `q ↦ (3/8)q`, orientation-preserving;
- arc I hole to the left band edge, and arc III hole to the right band edge, both via the coface.

The library curve `BoundaryPeriodicOutside.gamma` has `det(∂_t γ, ∂_u γ) = det((-3,0), (0,-1/4)) = 3/4 > 0` at `t = 1/2,
u = 0`. The loop parameter runs opposite to the outside time `2 - 2z`.

Consistency then forces `epsS(s) · κ(rN) = -1`, i.e. **`(rL, rN) = (true, s)`**. This will be checked in Lean by the
`Λ₀` construction itself: an inconsistent rN makes the cut-disk Schoenflies boundary data non-monotone.

## Next in my lane (no wait, no duplicate writer)

1. **E1.3b.** The slab map `(q, θ) ↦ slabMap θ (Λ₀ (levelNormal θ q))`, with `Λ₀` as an explicit hypothesis structure.
   Continuity, injectivity, and the prescribed coface and parent values follow from receipts 51 and 52.
2. **E2 design.** The window walls are the window parts of the target spanning ribbon. `C_∩` and `C_∪` are the clasp
   sheets of `WhiteheadSpanningDisk`. They must be matched with source walls whose floor and ceiling traces are
   `Λ₀`-images of the reference cross.

   The global consistency condition is that the source slab+window monodromy equals the target's. It involves the
   plumbing twist `τ_c`, which is the time-`2π` flow, supported where `weight ∈ (0,1)`. It is being computed explicitly
   before any further window code.

Tools located (no request needed):
- `Schoenflies.jordan_schoenflies_of_homeomorph`: ambient planar extension of a Jordan-curve homeomorphism;
- `closedBallHomeomorphExtension`: ball cone extension in any dimension;
- `ApproximatesLinearOn.toHomeomorph`: identity plus contraction is a homeomorphism.

Not claimed: `Λ₀`, the slab image, E2, the gluing, ψ, CP3. No Casson/DET/HC/Poincaré claim. No public push.
