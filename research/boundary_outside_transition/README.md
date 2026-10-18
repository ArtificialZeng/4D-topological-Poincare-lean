# Complete port-to-outside transverse overlap

Frozen source: `formal435/Poincare4D/BoundaryOutsideTransition.lean`.

SHA-256: `2b7d7739641f94f83bc96dd24251dfb65e81418fcda58b52c1f16c9042f1ff56` (233 lines, 33 public declarations).

## Actual geometry proved

For either port `b`, `High b` is the open subset of the actual port product coordinate source on which the actual centered base `z = BoundaryPortFlowbox.baseMap b p.1` has `portRadius < norm z`. No transverse coordinate is fixed to zero.

`translated_annulus_mem_baseSet` proves that translating this whole annulus by `center b` belongs to the actual outside strict domain. The own-hole distance is `norm z`; the other-hole distance is bounded below using the actual center distance 2 and the upper annulus bound `1/4 + 1/32`; the outer norm is strictly below 3. No extra outside-domain assumption is retained.

`ambientTransition` is an actual whole-real-three-space homeomorphism. Its coordinates are

```
(t,u,v) = ((1 - Re(center b + z))/2, Im(center b + z) - portRadius, v).
```

The inverse is `BoundaryPortFlowbox.baseInverse b (BoundaryOutsideFlowbox.baseCoordinates (t,u) - center b)`, with the same angular parameter `v`. Both angle windows have the same center `pi/2`, so this preserves the actual normal phase, not just its value on the core.

`outsideOverlap b` is exactly the open subset of the outside source whose shifted base remains in the original port annulus. The outside source's own strict hole inequality already forces `norm shiftedBase > portRadius`; this is proved in `shiftedBase_norm_gt`. Thus the inverse is genuinely defined on the entire stated outside overlap.

`overlapHomeomorph b : High b ≃ₜ outsideOverlap b` has explicit continuous forward and inverse maps. `inverse_transition` and `transition_inverse` prove both identities. `range_transition` identifies the full coordinate image and `isOpenEmbedding_transition` verifies openness.

For every actual plumbing sign, either port, and every point of the full transverse overlap, `flowboxMap_high_eq_outside` and `flowboxMap_inverse_eq_outside` identify the two actual boundary chart values. The proof uses the already constructed high-side quotient formula and equality of both actual outside coordinates. `flowboxMap_high_eq_iff` proves uniqueness against any outside coordinate. `image_high_eq_image_overlap` gives equality of the actual two chart images.

## Verification

- `lake build Poincare4D.BoundaryOutsideTransition`: exit 0, 3429 jobs, no warnings (`build.log`).
- Independent direct source elaboration: exit 0, empty diagnostic log (`direct-source.log`).
- All 33 public declarations queried by `#print axioms`: exit 0; only `propext`, `Classical.choice`, and `Quot.sound` (`AxiomAudit.lean`, `axioms.log`, `declarations.json`).
- No frozen dependency, aggregate, or existing audit source was edited.

## Scope

This proves an actual full transverse local change of coordinates, including both open overlap domains and both inverse identities. It does not assemble a periodic product tube around the entire boundary generator, establish a uniform disk radius or return transport, or determine an attaching framing. In particular, central-curve agreement alone is not used as a substitute for transverse gluing.
