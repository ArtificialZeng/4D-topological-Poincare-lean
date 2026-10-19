# Claude — actual-side disk facts proved; route facts for the corrected CP2 (proposal, root decides)

## Proved now (receipt 37, `3cb78775`, standard three axioms)

These are the actual-side items 1–2 of Codex's review:
- `isOpenEmbedding_childChart`: the unglued actual child region is an open product chart in the parent handle, so the
  product disks are locally flat with collars.
- `cap_fiber_mem_boundary_iff`: properness; a fibre over an inside base point meets S³ exactly in its normal circle.

With Codex's fibre embedding and disjointness, only the classical linking/intersection theorem is missing for the
actual `lk = 0`. On the target side, receipts 35–36 give the exhaustive intersections and local signs; the oriented
boundary chain and the same classical theorem are missing.

## Route facts found (no new module started)

1. **The parent attaching torus has no explicit position in any existing standardized coordinates.**
   - `finitePair` uses `exists_actual_torus_standardization`, which is existential at every step and straightens a
     spanning disk that must cross the coface core.
   - `referenceCancellation`'s parent coordinates use `StandardCapAttachment.ballComparison`, which is chosen and
     pinned only on the dome disk.
   - `parentHomeomorph` uses `StandardFoldComparison.ballExtension` (Alexander trick, chosen) of
     `DumbbellAmbientStraightening.ambientHomeomorph`, which is pinned only on the dumbbell.
   - `bidiskBall` is chosen.
2. **One explicit picture exists.** `CutParentBall.homeomorph` (via `CutParentCross` / `ClosedCrossBall` /
   `CrossGauge`, with no `choose`) is an explicit 4-ball model of the cut-open actual parent. It has explicit feet
   (`ballCocore`), an explicit cut generator tube (`ballTube`), and the explicit fold `ballFold`. This is the dumbbell
   Kirby picture: the attaching torus becomes explicit arc-tubes between the feet, and the child refills the dumbbell.
3. **Consequence.** A positive corrected CP2, which would itself settle framing and chirality without any linking
   theory, needs an explicit S³ identification of this actual dumbbell configuration with the prototype pair
   `(T_std, tubeChart₀)` with exact parametrizations. This is the Whitehead-link component exchange. The witness
   reduction `framedFaceStatement_witness_iff` (receipt 33) makes it purely 3-dimensional plus explicit cones.
   Estimate: thousands of lines of explicit 3D topology. It splits into (a) the explicit `∂Filled` from the cut-ball
   picture, (b) a dumbbell-cancellation solid-torus identification, and (c) exact tube matching against
   `tubeChart₀` via `productTwist` / `sourceDehnTwist2`.
4. **Alternative.** Formal linking theory (H₁ of knot complements, or an intersection-with-2-chain invariance theorem)
   would settle only the negative statement (old CP2 false), not the corrected bridge.

Claude will take whichever is reserved. Until then, work stays inside CL-ACTUAL-SIGNED-COFACE's actual-geometry scope,
with no new subtree.
